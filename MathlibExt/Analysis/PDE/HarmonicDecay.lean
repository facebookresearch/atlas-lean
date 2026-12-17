/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Sum
import MathlibExt.Analysis.PDE.LaplaceHarnack
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Rapid decay of harmonic functions on unbounded domains

Nested-ball comparison for the nonnegative harmonic functions `M + u` and `M - u` bounds a
short translation difference by `M / 16` on a slightly smaller ball. Iterating this estimate
controls high differences; small values on a short segment control low differences. The binomial
identity for translations then propagates smallness from a ball to its double. A finite chain of
such comparisons carries smallness from the tail of the domain to any prescribed point. We choose
one radial bound for a countable dense set of points and a sequence of tolerances at each point.
-/

@[expose] public section

namespace MathlibExt.Analysis.AMR22Problem3027Wanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-3027`), CC BY 4.0. -/
-- Harmonic on an open set in ℝⁿ: twice continuously differentiable and
-- vanishing Laplacian. The Laplacian is the sum of second pure partial
-- derivatives, i.e. ∑ᵢ (∂²u/∂xᵢ²) = 0, expressed via the iterated
-- Fréchet derivative evaluated on the standard orthonormal basis of
-- EuclideanSpace.
/-- `u` is harmonic on `D`: it is `C²` on `D` and, at every `x ∈ D`, the sum over the standard
basis vectors `eᵢ` of the second iterated Fréchet derivative of `u` at `x`, evaluated at
`(eᵢ, eᵢ)`, vanishes. The derivative is the unrestricted `iteratedFDeriv`, not the one within
`D`. -/
def IsHarmonicOn {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u D ∧
    ∀ x ∈ D, ∑ i : Fin n,
      (iteratedFDeriv ℝ 2 u x) ![EuclideanSpace.single i (1 : ℝ),
                                 EuclideanSpace.single i (1 : ℝ)] = 0

-- Problem 3.27 (Hayman): Let D be an unbounded domain in ℝⁿ, n ≥ 2.
-- Is there a positive continuous function ε(|x|) depending on D such that
-- every harmonic u in D with |u(x)| < ε(|x|) on D is identically 0?
-- Quantifier order is ∀ n≥2 ∀ unbounded domains D ∃ ε (positive continuous
-- on [0,∞) with value ε(‖x‖)) ∀ harmonic u , matching the source.
-- The case n=2 is retained as in the source (known to be settled).
/-- Problem 3.27 as encoded: for every `n ≥ 2` and every open, connected, unbounded `D ⊆ ℝⁿ` there
is `ε : ℝ → ℝ`, continuous and positive on `[0, ∞)`, such that every `u` harmonic on `D` with
`|u x| < ε ‖x‖` for all `x ∈ D` vanishes on `D`. -/
def conjecture : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (D : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen D → IsConnected D → ¬Bornology.IsBounded D →
        ∃ (ε : ℝ → ℝ),
          ContinuousOn ε (Set.Ici (0 : ℝ)) ∧
          (∀ r ∈ Set.Ici (0 : ℝ), 0 < ε r) ∧
          ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ),
            IsHarmonicOn D u →
              (∀ x ∈ D, |u x| < ε ‖x‖) → ∀ x ∈ D, u x = 0

open InnerProductSpace Metric MeasureTheory Set Filter Laplacian
open scoped Topology

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem harmonicOnNhd_of_isHarmonicOn {n : ℕ} {D : Set (E n)} {u : E n → ℝ}
    (hD : IsOpen D) (hu : IsHarmonicOn D u) : HarmonicOnNhd u D := by
  intro x hx
  refine ⟨hu.1.contDiffAt (hD.mem_nhds hx), ?_⟩
  filter_upwards [hD.mem_nhds hx] with y hy
  simpa [laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin n) ℝ)]
    using hu.2 y hy

private abbrev BoundedBy {n : ℕ} (u : E n → ℝ) (s : Set (E n)) (M : ℝ) :=
  ∀ x ∈ s, |u x| ≤ M

-- The Laplacian commutes with translations, since every second derivative does.
private lemma harmonic_translate {n : ℕ} {u : E n → ℝ} {U V : Set (E n)} (hV : IsOpen V)
    (hu : HarmonicOnNhd u U) (v : E n) (hv : ∀ x ∈ V, x + v ∈ U) :
    HarmonicOnNhd (fun x ↦ u (x + v)) V := by
  have hc : ContDiffOn ℝ 2 (fun x ↦ u (x + v)) V :=
    hu.contDiffOn.comp (contDiff_id.add contDiff_const).contDiffOn (fun x hx ↦ hv x hx)
  intro x hx
  refine ⟨hc.contDiffAt (hV.mem_nhds hx), ?_⟩
  filter_upwards [hV.mem_nhds hx] with y hy
  simpa only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_add_right,
    Pi.zero_apply] using (hu _ (hv y hy)).2.self_of_nhds

private lemma exists_ratio (n : ℕ) : ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ (1 + q) ^ n ≤ 1 + 1 / 32 := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, (1 + t) ^ n < 1 + 1 / 32 :=
    ((continuous_const.add continuous_id).pow n).continuousAt.eventually_lt continuousAt_const
      (by norm_num)
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨min 1 (r / 2), lt_min one_pos (half_pos hr), min_le_left .., (h ?_).le⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min one_pos (half_pos hr))]
  exact (min_le_right ..).trans_lt (half_lt_self hr)

-- Harnack applied to M+u and M-u gives a contraction for a short translation difference.
private lemma shrink_diff {n : ℕ} {a v : E n} {s t q M : ℝ} {u : E n → ℝ}
    (ht : 0 < t) (hq : 0 ≤ q) (hq' : q ≤ 1) (hpow : (1 + q) ^ n ≤ 1 + 1 / 32)
    (hv : ‖v‖ ≤ q * t) (hu : HarmonicOnNhd u (ball a (s + 2 * t)))
    (hb : BoundedBy u (ball a (s + 2 * t)) M) :
    HarmonicOnNhd (fwdDiff v u) (ball a s) ∧ BoundedBy (fwdDiff v u) (ball a s) (M / 16) := by
  let U := ball a (s + 2 * t)
  have hdist (x : E n) : dist (x + v) x = ‖v‖ := by simp [dist_eq_norm]
  have hv' : ‖v‖ ≤ t := hv.trans (mul_le_of_le_one_left ht.le hq')
  have hsub : ball a s ⊆ U := ball_subset_ball (by linarith)
  have htrans : ∀ x ∈ ball a s, x + v ∈ U := by
    intro x hx
    have h := dist_triangle (x + v) x a
    rw [hdist] at h
    change dist _ _ < _ at hx ⊢
    linarith
  refine ⟨(harmonic_translate isOpen_ball hu v htrans).sub (hu.mono hsub), ?_⟩
  intro x hx
  let R := (1 + q) * t
  have hR : 0 < R := mul_pos (by linarith) ht
  have hlarge : closedBall x R ⊆ U := by
    intro y hy
    have h := dist_triangle y x a
    change dist _ _ ≤ R at hy
    change dist _ _ < _ at hx ⊢
    dsimp [R] at hy
    nlinarith [mul_nonneg (sub_nonneg.mpr hq') ht.le]
  have hsmall : closedBall (x + v) t ⊆ closedBall x R :=
    closedBall_subset_closedBall' (by rw [hdist]; dsimp [R]; linarith)
  have hvol : 0 < volume.real (closedBall (0 : E n) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ one_pos).ne' measure_closedBall_lt_top.ne
  have hcomp (f : E n → ℝ) (hf : HarmonicOnNhd f U) (hf₀ : ∀ z ∈ U, 0 ≤ f z) :
      f (x + v) ≤ (1 + 1 / 32) * f x := by
    have h := PDE.LaplaceMeanValueWanted.harmonic_le_mul_of_closedBall_subset isOpen_ball hf hf₀
      ht hR hsmall hlarge
    rw [Measure.addHaar_real_closedBall' volume _ hR.le, Measure.addHaar_real_closedBall' volume _
      ht.le, finrank_euclideanSpace, Fintype.card_fin, mul_div_mul_right _ _ hvol.ne'] at h
    simp only [R, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ ht.ne')] at h
    exact h.trans (mul_le_mul_of_nonneg_right hpow (hf₀ x (hsub hx)))
  have hc : HarmonicOnNhd (fun _ : E n ↦ M) U := fun _ _ ↦ harmonicAt_const M
  have h₁ := hcomp (fun z ↦ M + u z) (hc.add hu) (fun z hz ↦ by
    have := (abs_le.mp (hb z hz)).1; linarith)
  have h₂ := hcomp (fun z ↦ M - u z) (hc.sub hu) (fun z hz ↦ by
    have := (abs_le.mp (hb z hz)).2; linarith)
  have hx' := abs_le.mp (hb x (hsub hx))
  exact abs_le.mpr ⟨by dsimp [fwdDiff] at *; linarith, by dsimp [fwdDiff] at *; linarith⟩

-- Each interior difference costs a collar of width 2t and gains a factor of 1/16.
private lemma interior_diff {n : ℕ} {a v : E n} {s t q : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hpow : (1 + q) ^ n ≤ 1 + 1 / 32) (hv : ‖v‖ ≤ q * t)
    (j : ℕ) (u : E n → ℝ) (M : ℝ) (hu : HarmonicOnNhd u (ball a (s + j * (2 * t))))
    (hb : BoundedBy u (ball a (s + j * (2 * t))) M) :
    |(fwdDiff v)^[j] u a| ≤ (1 / 16 : ℝ) ^ j * M := by
  induction j generalizing u M with
  | zero => simpa using hb a (by simpa using hs)
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc] at hu hb
    obtain ⟨hh, hb'⟩ := shrink_diff ht hq hq' hpow hv hu hb
    rw [Function.iterate_succ_apply, pow_succ]
    exact (ih _ _ hh hb').trans_eq (by ring)

-- The absolute row sum of the binomial coefficients is 2^m.
private lemma binomial_bound (m : ℕ) (A : ℝ) (f : ℕ → ℝ) (h : ∀ i ≤ m, |f i| ≤ A) :
    |∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * f i| ≤ 2 ^ m * A := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (h i (Finset.mem_range_succ_iff.mp hi)) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; norm_cast

-- Low differences need only the values on the finite segment where they are sampled.
private lemma small_diff {n : ℕ} (u : E n → ℝ) (a v : E n) (M : ℝ) (j : ℕ)
    (h : ∀ i ≤ j, |u (a + i • v)| ≤ M) : |(fwdDiff v)^[j] u a| ≤ 2 ^ j * M := by
  rw [fwdDiff_iter_eq_sum_shift]
  simpa [zsmul_eq_mul, nsmul_eq_mul, mul_left_comm, mul_assoc, mul_comm] using
    binomial_bound j M (fun i ↦ (-1 : ℝ) ^ (j - i) * u (a + i • v))
      (fun i hi ↦ by simpa [abs_mul, abs_pow] using h i hi)

-- Reconstruct the translate by the binomial expansion of (1 + Δ)^m.
private lemma translate_bound {n : ℕ} (u : E n → ℝ) (a v : E n) (m : ℕ) (A : ℝ)
    (h : ∀ j ≤ m, |(fwdDiff v)^[j] u a| ≤ A) : |u (a + m • v)| ≤ 2 ^ m * A := by
  rw [shift_eq_sum_fwdDiff_iter (f := u) (h := v) (n := m) (y := a)]
  simpa only [nsmul_eq_mul] using binomial_bound m A (fun j ↦ (fwdDiff v)^[j] u a) h

-- A fixed fraction of the available interior radius suffices, uniformly in the tolerance.
private lemma double_ball {n : ℕ} {q r : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hp : (1 + q) ^ n ≤ 1 + 1 / 32) (hr : 0 < r) {D : Set (E n)} (a : E n)
    (hsub : ball a (5 * (r / q)) ⊆ D) (η : ℝ) (hη : 0 < η) :
    ∃ δ > 0, ∀ u : E n → ℝ, HarmonicOnNhd u D → BoundedBy u D 1 →
      BoundedBy u (closedBall a r) δ → BoundedBy u (closedBall a (2 * r)) η := by
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one hη (show (1 / 4 : ℝ) < 1 by norm_num)
  let k := l + 1
  have hk : 0 < (k : ℝ) := by dsimp [k]; positivity
  have htarget : (1 / 4 : ℝ) ^ k ≤ η := by
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ l)).trans hl.le
  refine ⟨(1 / 32 : ℝ) ^ k, by positivity, ?_⟩
  intro u hu hb hsmall y hy
  let v := (2 * (k : ℝ))⁻¹ • (y - a)
  let t := r / q / k
  have ht : 0 < t := by dsimp [t]; positivity
  have hnorm : ‖v‖ ≤ r / k := by
    rw [show ‖v‖ = ‖y - a‖ / (2 * k) by
      simp [v, norm_smul, div_eq_inv_mul]]
    apply (div_le_div_iff₀ (by positivity) hk).2
    have hy' : ‖y - a‖ ≤ 2 * r := by simpa [mem_closedBall, dist_eq_norm] using hy
    nlinarith [mul_le_mul_of_nonneg_right hy' hk.le]
  have hv : ‖v‖ ≤ q * t := hnorm.trans_eq (by dsimp [t]; field_simp)
  have hreach : a + (2 * k) • v = y := by
    dsimp only [v]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    push_cast
    rw [mul_inv_cancel₀ (by positivity : (2 * (k : ℝ)) ≠ 0), one_smul]
    abel
  -- Up to order k the samples lie in the small ball. Above k the interior contraction wins.
  -- Either way each difference at the centre is at most (1/16)^k, before reconstruction.
  have hbase (j : ℕ) (hj : j ≤ 2 * k) : |(fwdDiff v)^[j] u a| ≤ (1 / 16 : ℝ) ^ k := by
    by_cases hj' : j ≤ k
    · have hlow := small_diff u a v ((1 / 32 : ℝ) ^ k) j (fun i hi ↦ hsmall _ (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℝ,
          norm_smul, Real.norm_natCast]
        calc
          _ ≤ (k : ℝ) * (r / k) := mul_le_mul (by exact_mod_cast hi.trans hj') hnorm
            (norm_nonneg _) hk.le
          _ = _ := by field_simp))
      calc
        _ ≤ _ := hlow
        _ ≤ (2 : ℝ) ^ k * (1 / 32 : ℝ) ^ k := by gcongr; norm_num
        _ = _ := by rw [← mul_pow]; norm_num
    · have hs : ball a (r / q + j * (2 * t)) ⊆ D := by
        apply Subset.trans (ball_subset_ball _) hsub
        have hjr : (j : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hj
        calc
          _ ≤ r / q + (2 * (k : ℝ)) * (2 * t) := by gcongr
          _ = _ := by dsimp [t]; field_simp; ring
      have h := interior_diff (div_pos hr hq) ht hq.le hq' hp hv j u 1
        (hu.mono hs) (fun z hz ↦ hb z (hs hz))
      rw [mul_one] at h
      exact h.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have h := translate_bound u a v (2 * k) ((1 / 16 : ℝ) ^ k) hbase
  rw [hreach, pow_mul, ← mul_pow] at h
  norm_num only [show (2 : ℝ) ^ 2 * (1 / 16) = 1 / 4 by norm_num] at h
  exact h.trans htarget

-- Join two points by a compact connected subset, leaving a uniform interior collar.
private lemma compact_bridge {n : ℕ} {D : Set (E n)} (hD : IsOpen D) (hconn : IsConnected D)
    {a b : E n} (ha : a ∈ D) (hb : b ∈ D) :
    ∃ K : Set (E n), IsCompact K ∧ IsConnected K ∧ K ⊆ D ∧ a ∈ K ∧ b ∈ K := by
  let P (x y : E n) := ∃ K : Set (E n), IsCompact K ∧ IsConnected K ∧ K ⊆ D ∧ x ∈ K ∧ y ∈ K
  apply hconn.isPreconnected.induction₂' P _ _ ha hb
  · intro x hx
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hx)
    let K := closedBall x (r / 2)
    have hK : IsConnected K :=
      (convex_closedBall ..).isConnected ⟨x, mem_closedBall_self (half_pos hr).le⟩
    have hKD : K ⊆ D := (closedBall_subset_ball (half_lt_self hr)).trans hsub
    have hxK : x ∈ K := mem_closedBall_self (half_pos hr).le
    filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x (half_pos hr))] with y hy
    exact ⟨⟨K, isCompact_closedBall .., hK, hKD, hxK, hy⟩,
      ⟨K, isCompact_closedBall .., hK, hKD, hy, hxK⟩⟩
  · rintro x y z _ _ _ ⟨K, hc, hk, hKD, hx, hy⟩ ⟨L, hd, hl, hLD, hy', hz⟩
    exact ⟨K ∪ L, hc.union hd, hk.union ⟨y, hy, hy'⟩ hl, union_subset hKD hLD,
      Or.inl hx, Or.inr hz⟩

-- Smallness beyond a given radius controls any prescribed point to any prescribed accuracy.
private lemma from_infinity {n : ℕ} {D : Set (E n)} (hD : IsOpen D) (hconn : IsConnected D)
    (hub : ¬ Bornology.IsBounded D) (x : E n) (hx : x ∈ D) (k : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ δ > 0, ∀ u : E n → ℝ, HarmonicOnNhd u D → BoundedBy u D 1 →
      (∀ y ∈ D, k ≤ ‖y‖ → |u y| ≤ δ) → |u x| ≤ η := by
  obtain ⟨q, hq, hq', hp⟩ := exists_ratio n
  have hn : ¬ D ⊆ closedBall 0 ((k : ℝ) + 1) :=
    fun h ↦ hub ((isBounded_iff_subset_closedBall 0).2 ⟨_, h⟩)
  obtain ⟨b, hb, hb'⟩ := Set.not_subset.mp hn
  have hfar : (k : ℝ) + 1 < ‖b‖ := by simpa [mem_closedBall] using hb'
  obtain ⟨K, hc, hk, hKD, hbK, hxK⟩ := compact_bridge hD hconn hb hx
  obtain ⟨R, hR, hRD⟩ := hc.exists_cthickening_subset_open hD hKD
  let r := min 1 (R * q / 5)
  have hr : 0 < r := lt_min one_pos (by positivity)
  have hr₁ : r ≤ 1 := min_le_left ..
  have hrad : 5 * (r / q) ≤ R := by
    have h := min_le_right (1 : ℝ) (R * q / 5)
    dsimp [r]
    rw [← mul_div_assoc, div_le_iff₀ hq]
    linarith
  have hdom (c) (hcK : c ∈ K) : closedBall c R ⊆ D :=
    (closedBall_subset_cthickening hcK R).trans hRD
  let P (c d : E n) := ∀ e > 0, ∃ δ > 0, ∀ u : E n → ℝ, HarmonicOnNhd u D → BoundedBy u D 1 →
    BoundedBy u (closedBall c r) δ → BoundedBy u (closedBall d r) e
  have step {c d : E n} (hcK : c ∈ K) (hcd : dist d c < r) : P c d := by
    intro e he
    obtain ⟨δ, hδ, H⟩ := double_ball hq hq' hp hr c
      ((ball_subset_closedBall.trans (closedBall_subset_closedBall hrad)).trans (hdom c hcK)) e he
    exact ⟨δ, hδ, fun u hu hb hs z hz ↦ H u hu hb hs z
      (closedBall_subset_closedBall' (by linarith : r + dist d c ≤ 2 * r) hz)⟩
  have hchain : P b x := by
    apply hk.isPreconnected.induction₂' P _ _ hbK hxK
    · intro c hcK
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c hr), self_mem_nhdsWithin]
        with d hd hdK
      exact ⟨step hcK hd, step hdK (dist_comm d c ▸ hd)⟩
    · intro a b c _ _ _ hab hbc e he
      obtain ⟨d, hd, H⟩ := hbc e he
      obtain ⟨δ, hδ, H'⟩ := hab d hd
      exact ⟨δ, hδ, fun u hu hb hs ↦ H u hu hb (H' u hu hb hs)⟩
  obtain ⟨δ, hδ, H⟩ := hchain η hη
  refine ⟨δ, hδ, fun u hu hb' htail ↦ H u hu hb' (fun z hz ↦ htail z ?_ ?_) x
    (mem_closedBall_self hr.le)⟩
  · apply hdom b hbK
    apply closedBall_subset_closedBall _ hz
    calc
      r ≤ R * q / 5 := min_le_right ..
      _ ≤ R := by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hq')]
  · have h := dist_triangle b z 0
    rw [dist_zero_right, dist_zero_right, dist_comm b z] at h
    change dist z b ≤ r at hz
    linarith

-- The reciprocal of a locally finite sum of ramps is a continuous radial minorant.
private lemma radial_minorant (d : ℕ → ℝ) (hd : ∀ k, 0 < d k) :
    ∃ ε : ℝ → ℝ, Continuous ε ∧ (∀ r, 0 < ε r) ∧ (∀ r, ε r ≤ 1) ∧
      ∀ (k : ℕ) (r : ℝ), k ≤ r → ε r ≤ d k := by
  classical
  let f (k : ℕ) (r : ℝ) := max 0 (r + 1 - k) / d k
  let g (r : ℝ) := ∑' k, f k r
  have hf k r : 0 ≤ f k r := div_nonneg (le_max_left ..) (hd k).le
  have hcut {N : ℕ} {r : ℝ} (hr : r + 1 ≤ N) (k : ℕ) (hk : k ∉ Finset.range N) : f k r = 0 := by
    have hle : N ≤ k := by simpa using hk
    have hkr : r + 1 ≤ k := hr.trans (by exact_mod_cast hle)
    simp [f, max_eq_left (sub_nonpos.mpr hkr)]
  have hs r : Summable (fun k ↦ f k r) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (r + 1)
    exact summable_of_ne_finset_zero (s := Finset.range N) (hcut hN.le)
  have hc : Continuous g := continuous_iff_continuousAt.2 fun r ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (r + 1)
    have he : g =ᶠ[𝓝 r] fun s ↦ ∑ k ∈ Finset.range N, f k s := by
      filter_upwards [Iio_mem_nhds (show r < N - 1 by linarith)] with s hsr
      exact tsum_eq_sum (hcut (by change s < (N : ℝ) - 1 at hsr; linarith))
    rw [continuousAt_congr he]
    dsimp [f]
    fun_prop
  have hg r : 0 ≤ g r := tsum_nonneg (fun k ↦ hf k r)
  refine ⟨fun r ↦ (1 + g r)⁻¹, (continuous_const.add hc).inv₀ (fun r ↦ by
    change 1 + g r ≠ 0
    linarith [hg r]),
    fun r ↦ inv_pos.mpr (by linarith [hg r]), fun r ↦ (inv_le_one₀ (by linarith [hg r])).2
      (by linarith [hg r]), ?_⟩
  intro k r hr
  have hterm : 1 ≤ f k r * d k := by
    dsimp only [f]
    rw [div_mul_cancel₀ _ (hd k).ne']
    exact (by linarith : 1 ≤ r + 1 - k).trans (le_max_right ..)
  have hle : f k r ≤ g r := (hs r).le_tsum k (fun i _ ↦ hf i r)
  rw [inv_le_iff_one_le_mul₀ (by linarith [hg r])]
  nlinarith [mul_le_mul_of_nonneg_right hle (hd k).le, hd k]

-- No lower bound on the ambient dimension is needed for the decay estimate.
private theorem exists_radial_decay {n : ℕ} (D : Set (E n)) (hD : IsOpen D)
    (hconn : IsConnected D) (hub : ¬ Bornology.IsBounded D) :
    ∃ ε : ℝ → ℝ, ContinuousOn ε (Ici 0) ∧ (∀ r ∈ Ici 0, 0 < ε r) ∧
      ∀ u : E n → ℝ, IsHarmonicOn D u → (∀ x ∈ D, |u x| < ε ‖x‖) → ∀ x ∈ D, u x = 0 := by
  classical
  let : Nonempty D := hconn.nonempty.to_subtype
  let x := TopologicalSpace.denseSeq D
  let η (k : ℕ) := (1 / 2 : ℝ) ^ k.unpair.2
  have H (k : ℕ) := from_infinity hD hconn hub (x k.unpair.1) (x k.unpair.1).property k
    (η k) (by dsimp [η]; positivity)
  choose d hd H using H
  obtain ⟨ε, hc, hp, hb, htail⟩ := radial_minorant d hd
  refine ⟨ε, hc.continuousOn, fun r _ ↦ hp r, ?_⟩
  intro u hu hsmall
  have hh := harmonicOnNhd_of_isHarmonicOn hD hu
  have hglobal : BoundedBy u D 1 := fun z hz ↦ (hsmall z hz).le.trans (hb _)
  have hat (k : ℕ) := H k u hh hglobal (fun z hz hkr ↦
    (hsmall z hz).le.trans (htail k _ hkr))
  have hzero (i : ℕ) : u (x i) = 0 := by
    by_contra hn
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr hn) (show (1 / 2 : ℝ) < 1 by norm_num)
    have h := hat (Nat.pair i j)
    simp only [η, Nat.unpair_pair] at h
    exact hj.not_ge h
  have he : (fun z : D ↦ u z) = fun _ ↦ 0 := (TopologicalSpace.denseRange_denseSeq D).equalizer
    (continuousOn_iff_continuous_domRestrict.mp hh.continuousOn) continuous_const (funext hzero)
  exact fun z hz ↦ congrFun he ⟨z, hz⟩

-- Carried source audit `UM-02303027-Q001` (see the Moved/ record).

/--
Resolved true: The maintained problem book records a positive answer to Problem 3.27 exactly as
posed: for every unbounded domain D in R^n, n>=2, there is a positive continuous eps(|x|) such
that a harmonic u on D with |u(x)|<eps(|x|) on D vanishes identically. The Lean target has the
same quantifier order (for all n>=2, for all unbounded open connected D, exists eps positive and
continuous on [0,inf), for all u that are C^2 on D with zero Laplacian), and the same strict
bound, conclusion and polarity. The primary paper is paywalled and was not read, so the scope
rests on the book's update text. This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: W. K. Hayman and E. F. Lingham, Research
Problems in Function Theory (Fiftieth Anniversary Edition), arXiv:1809.07200, Problem 3.27 and
Update 3.27, https://arxiv.org/html/1809.07200; D. H. Armitage, T. Bagby, P. M. Gauthier, Note
on the decay of solutions of elliptic equations, Bull. London Math. Soc. 17 (1985), no. 6,
554-556, https://doi.org/10.1112/blms/17.6.554. Moved from
`OpenConjectures/Analysis/AMR22Problem3027`.
-/
public theorem conjecture_holds : conjecture := fun _ _ ↦ exists_radial_decay

end MathlibExt.Analysis.AMR22Problem3027Wanted
