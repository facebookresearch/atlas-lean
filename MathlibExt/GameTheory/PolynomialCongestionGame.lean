/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.AffineCongestionGame
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Lean.Elab.Tactic.Omega

/-! # Smoothness of polynomial congestion games

We prove the analytic smoothness bound for unweighted atomic congestion games whose
latencies are polynomials of degree at most `d` with nonnegative coefficients. The bound is
expressed using the unique root `φ > 1` of `φ^(d+1) = (1+φ)^d` for `d > 0`.
This is not a claim of integer-load tightness.

## References

* Baruch Awerbuch, Yossi Azar and Amir Epstein, *The Price of Routing Unsplittable Flow*,
  STOC 2005.
* Sebastian Aland et al., *Exact Price of Anarchy for Polynomial Congestion Games*,
  STACS 2006.
* Tim Roughgarden, *Intrinsic Robustness of the Price of Anarchy*, JACM 2015.
-/

public section

noncomputable section

namespace MathlibExt.GameTheory.PolynomialCongestionGame

open Finset Set MathlibExt.GameTheory.PotentialGame MathlibExt.GameTheory.NoRegretDynamics

private def ratio (t : ℝ) : ℝ := t / (1 + t)

private theorem ratio_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ ratio t :=
  div_nonneg h (by linarith)

private theorem ratio_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : ratio s ≤ ratio t := by
  have ht := hs.trans hst
  unfold ratio
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

private def rootRatio (d : ℕ) (t : ℝ) : ℝ := t * ratio t ^ d

private theorem rootRatio_eq_one {d : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    rootRatio d t = 1 ↔ t ^ (d + 1) = (1 + t) ^ d := by
  have hn : 1 + t ≠ 0 := by linarith
  simp only [rootRatio, ratio, div_pow, mul_div_assoc', ← pow_succ']
  rw [div_eq_iff (pow_ne_zero _ hn), one_mul]

private theorem rootRatio_strictMonoOn (d : ℕ) : StrictMonoOn (rootRatio d) (Ici 1) := by
  intro s hs t ht hst
  have hs' : 1 ≤ s := hs
  have hpos : 0 < s := by linarith
  have ht' : 0 ≤ t := (hpos.trans hst).le
  unfold rootRatio
  calc
    _ < t * (ratio s) ^ d := mul_lt_mul_of_pos_right hst (pow_pos (div_pos hpos (by linarith)) _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (ratio_nonneg hpos.le) (ratio_mono hpos.le hst.le) _) ht'

private theorem rootRatio_continuousOn (d : ℕ) : ContinuousOn (rootRatio d) (Ici 1) := by
  have h : ContinuousOn ratio (Ici 1) :=
    continuous_id.continuousOn.div (continuous_const.add continuous_id).continuousOn
      (fun t ht => by have h : 1 ≤ t := ht; linarith)
  exact continuous_id.continuousOn.mul (h.pow d)

private theorem rootRatio_one_lt_one {d : ℕ} (hd : 0 < d) : rootRatio d 1 < 1 := by
  have h : (1 / 2 : ℝ) ^ d < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hd.ne'
  norm_num [rootRatio, ratio] at h ⊢
  exact h

private theorem one_le_rootRatio_last (d : ℕ) : 1 ≤ rootRatio d ((d : ℝ) + 1) := by
  let u : ℝ := (d : ℝ) + 1
  have hu : 1 ≤ u := by
    exact le_add_of_nonneg_left (Nat.cast_nonneg d)
  have hu' : 0 < 1 + u := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hs : ratio u - 1 = -1 / (1 + u) := by
    unfold ratio
    field_simp
    ring
  have hd : (d : ℝ) = u - 1 := by dsimp [u]; ring
  have hB := one_add_mul_sub_le_pow (show -1 ≤ ratio u from by
    exact (by norm_num : (-1 : ℝ) ≤ 0).trans (ratio_nonneg hu0)) d
  change 1 ≤ u * ratio u ^ d
  calc
    _ ≤ 2 * u / (1 + u) := (le_div_iff₀ hu').2 (by linarith)
    _ = u * (1 + (d : ℝ) * (ratio u - 1)) := by rw [hs, hd]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hB hu0

private theorem root_exists_in_Ioc (d : ℕ) (hd : 0 < d) :
    ∃ t ∈ Ioc 1 ((d : ℝ) + 1), t ^ (d + 1) = (1 + t) ^ d := by
  have hle : (1 : ℝ) ≤ (d : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg d)
  have hsubset : Icc (1 : ℝ) ((d : ℝ) + 1) ⊆ Ici 1 := fun _ h => h.1
  have hlow := rootRatio_one_lt_one hd
  obtain ⟨t, ht, hr⟩ := intermediate_value_Icc hle ((rootRatio_continuousOn d).mono hsubset)
    (show (1 : ℝ) ∈ Icc (rootRatio d 1) (rootRatio d ((d : ℝ) + 1)) from
      ⟨hlow.le, one_le_rootRatio_last d⟩)
  have ht' : 1 < t := lt_of_le_of_ne ht.1 fun e => hlow.ne (e ▸ hr)
  have ht0 : 0 ≤ t := by linarith
  exact ⟨t, ⟨ht', ht.2⟩, (rootRatio_eq_one ht0).mp hr⟩

/-- For a positive degree, there is exactly one root above one of the polynomial congestion
bound equation `φ^(d+1) = (1+φ)^d`. -/
theorem existsUnique_polynomialRoot (d : ℕ) (hd : 0 < d) :
    ∃! t : ℝ, 1 < t ∧ t ^ (d + 1) = (1 + t) ^ d := by
  obtain ⟨t, ht, he⟩ := root_exists_in_Ioc d hd
  refine ⟨t, ⟨ht.1, he⟩, ?_⟩
  intro s hs
  apply (rootRatio_strictMonoOn d).injOn hs.1.le ht.1.le
  exact ((rootRatio_eq_one (by linarith [hs.1])).mpr hs.2).trans
    ((rootRatio_eq_one (by linarith [ht.1])).mpr he).symm

/-- If `d > 0`, `t > 1` and `t^(d+1) = (1+t)^d`, then `t ≤ d + 1`. -/
theorem polynomialRoot_le {d : ℕ} {t : ℝ} (hd : 0 < d) (ht : 1 < t)
    (he : t ^ (d + 1) = (1 + t) ^ d) : t ≤ (d : ℝ) + 1 := by
  obtain ⟨s, hs, hs'⟩ := root_exists_in_Ioc d hd
  have heq := (existsUnique_polynomialRoot d hd).unique ⟨ht, he⟩ ⟨hs.1, hs'⟩
  exact heq ▸ hs.2

private theorem rootRatio_mono {n : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    rootRatio n s ≤ rootRatio n t :=
  mul_le_mul hst (pow_le_pow_left₀ (ratio_nonneg hs) (ratio_mono hs hst) _) (pow_nonneg
    (ratio_nonneg hs) _) (hs.trans hst)

/-- The incumbent coefficient is `μ_d(φ) = d φ / ((d + 1) (1 + φ))`. -/
def smoothMu (d : ℕ) (φ : ℝ) : ℝ := (d : ℝ) / ((d : ℝ) + 1) * ratio φ

/-- The comparison coefficient is `λ_d(φ) = (1 - μ_d(φ)) φ^(d+1)`, where
`μ_d(φ) = d φ / ((d + 1) (1 + φ))`. -/
def smoothLambda (d : ℕ) (φ : ℝ) : ℝ := (1 - smoothMu d φ) * φ ^ (d + 1)

/-- For any nonnegative load ratio the incumbent coefficient is nonnegative and below one. -/
theorem smoothMu_mem_Ico (d : ℕ) {φ : ℝ} (hφ : 0 ≤ φ) : smoothMu d φ ∈ Ico 0 1 := by
  have hden : 0 < (d : ℝ) + 1 := by positivity
  have hr : ratio φ < 1 := by
    unfold ratio
    apply (div_lt_iff₀ (by linarith)).2
    linarith
  have hd : (d : ℝ) / ((d : ℝ) + 1) ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
  exact ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg _) hden.le) (ratio_nonneg hφ),
    (mul_le_mul_of_nonneg_right hd (ratio_nonneg hφ)).trans_lt (by simpa using hr)⟩

/-- For `φ ≥ 0`, the ratio of the comparison coefficient to one minus the incumbent coefficient
is `smoothLambda d φ / (1 - smoothMu d φ) = φ^(d+1)`. -/
theorem smoothLambda_div_one_sub_mu (d : ℕ) {φ : ℝ} (hφ : 0 ≤ φ) :
    smoothLambda d φ / (1 - smoothMu d φ) = φ ^ (d + 1) := by
  have h : 1 - smoothMu d φ ≠ 0 := sub_ne_zero.mpr (smoothMu_mem_Ico d hφ).2.ne.symm
  unfold smoothLambda
  rw [mul_comm, mul_div_cancel_right₀ _ h]

private theorem pow_mul_rootRatio_pred {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ (d - 1) * rootRatio (d - 1) x = x ^ d := by
  have hden : 1 + x ≠ 0 := by linarith
  simp only [rootRatio, ratio, div_pow]
  calc
    _ = x * x ^ (d - 1) := by field_simp [pow_ne_zero _ hden]
    _ = _ := by rw [← pow_succ', Nat.sub_add_cancel hd]

private theorem stationary_factor {d : ℕ} {φ : ℝ} (hd : 0 < d) (hφ : 0 ≤ φ)
    (he : φ ^ (d + 1) = (1 + φ) ^ d) :
    (d : ℝ) = smoothMu d φ * ((d : ℝ) + 1) * rootRatio (d - 1) φ := by
  have hden : (d : ℝ) + 1 ≠ 0 := by positivity
  have hμ : smoothMu d φ * ((d : ℝ) + 1) = (d : ℝ) * ratio φ := by
    unfold smoothMu
    field_simp [hden]
  have hf : ratio φ * rootRatio (d - 1) φ = rootRatio d φ := by
    rw [rootRatio, rootRatio]
    calc
      _ = φ * (ratio φ * ratio φ ^ (d - 1)) := by ring
      _ = _ := by rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [hμ, mul_assoc, hf, (rootRatio_eq_one hφ).mpr he, mul_one]

/-- Let `d` be a natural degree and let `φ > 1` satisfy `φ^(d+1) = (1+φ)^d`.
If `d = 0`, the equation gives `φ = 1`, so these hypotheses force `d > 0`. For each `x ≥ 0`,
`(1 + x)^d - smoothMu d φ * x^(d+1) ≤ smoothLambda d φ`. -/
theorem pow_add_one_sub_le_smoothLambda {d : ℕ} {φ x : ℝ} (hφ : 1 < φ)
    (he : φ ^ (d + 1) = (1 + φ) ^ d) (hx : 0 ≤ x) :
    (1 + x) ^ d - smoothMu d φ * x ^ (d + 1) ≤ smoothLambda d φ := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun hd0 => by
    subst d
    exact (ne_of_gt hφ) (by simpa only [Nat.zero_add, pow_one, pow_zero] using he)
  let μ := smoothMu d φ
  let f (x : ℝ) := (1 + x) ^ d - μ * x ^ (d + 1)
  have hφ0 : 0 ≤ φ := by linarith
  have hμ : 0 ≤ μ := (smoothMu_mem_Ico d hφ0).1
  have hc : 0 ≤ μ * ((d : ℝ) + 1) := by positivity
  have hder (x : ℝ) : HasDerivAt f
      ((d : ℝ) * (1 + x) ^ (d - 1) - μ * ((d : ℝ) + 1) * x ^ d) x := by
    have h₁ : HasDerivAt (fun y : ℝ => (1 + y) ^ d) ((d : ℝ) * (1 + x) ^ (d - 1)) x := by
      simpa only [Pi.pow_def, id_eq, mul_one] using ((hasDerivAt_id x).const_add (1 : ℝ)).pow d
    have h₂ := (hasDerivAt_pow (d + 1) x).const_mul μ
    simpa [f, Pi.sub_def, mul_assoc] using h₁.sub h₂
  have hder_eq (y : ℝ) (hy : 0 ≤ y) : deriv f y =
      ((d : ℝ) - μ * ((d : ℝ) + 1) * rootRatio (d - 1) y) * (1 + y) ^ (d - 1) := by
    rw [(hder y).deriv, ← pow_mul_rootRatio_pred hd hy]
    ring
  have hdif : Differentiable ℝ f := fun y => (hder y).differentiableAt
  have hcrit : (d : ℝ) = μ * ((d : ℝ) + 1) * rootRatio (d - 1) φ :=
    stationary_factor hd hφ0 he
  have hleft : MonotoneOn f (Icc 0 φ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 φ) hdif.continuous.continuousOn
      hdif.differentiableOn
    intro y hy
    have hy' : y ∈ Icc 0 φ := interior_subset hy
    rw [hder_eq y hy'.1]
    have hm := mul_le_mul_of_nonneg_left (rootRatio_mono (n := d - 1) hy'.1 hy'.2) hc
    exact mul_nonneg (sub_nonneg.mpr (hm.trans_eq hcrit.symm))
      (pow_nonneg (by linarith [hy'.1]) _)
  have hright : AntitoneOn f (Ici φ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici φ) hdif.continuous.continuousOn
      hdif.differentiableOn
    intro y hy
    have hy' : φ ≤ y := interior_subset hy
    have hy0 := hφ0.trans hy'
    rw [hder_eq y hy0]
    have hm := mul_le_mul_of_nonneg_left (rootRatio_mono (n := d - 1) hφ0 hy') hc
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hcrit.trans_le hm))
      (pow_nonneg (by linarith) _)
  have hmax : f x ≤ f φ := by
    rcases le_total x φ with h | h
    · exact hleft ⟨hx, h⟩ ⟨hφ0, le_rfl⟩ h
    · exact hright le_rfl h h
  have heq : f φ = smoothLambda d φ := by
    dsimp [f, smoothLambda, μ]
    rw [← he]
    ring
  exact hmax.trans_eq heq

/-- The comparison coefficient is positive for a positive root. -/
theorem smoothLambda_pos (d : ℕ) {φ : ℝ} (hφ : 0 < φ) : 0 < smoothLambda d φ :=
  mul_pos (sub_pos.mpr (smoothMu_mem_Ico d hφ.le).2) (pow_pos hφ _)

/-- Let `d` be a natural degree bound and `j ≤ d` a natural monomial index. Let `φ > 1` satisfy
`φ^(d+1) = (1+φ)^d`; this forces `d > 0`, since `d = 0` would give `φ = 1`. For each `x ≥ 0`,
`(1 + x)^j ≤ smoothLambda d φ + smoothMu d φ * x^(j+1)`. -/
theorem monomial_le_smoothCoefficients {d j : ℕ} {φ x : ℝ} (hj : j ≤ d)
    (hφ : 1 < φ) (he : φ ^ (d + 1) = (1 + φ) ^ d) (hx : 0 ≤ x) :
    (1 + x) ^ j ≤ smoothLambda d φ + smoothMu d φ * x ^ (j + 1) := by
  have hφpos : 0 < φ := by linarith
  have hμ : 0 ≤ smoothMu d φ := (smoothMu_mem_Ico d hφpos.le).1
  have hbase : 1 ≤ 1 + x := by linarith
  have hbase0 : 0 ≤ 1 + x := by linarith
  have hpow : x ^ (d + 1) ≤ (1 + x) ^ (d - j) * x ^ (j + 1) := by
    calc
      _ = x ^ (d - j) * x ^ (j + 1) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hx (by linarith) _) (pow_nonneg hx _)
  have hsplit : (1 + x) ^ (d - j) * (1 + x) ^ j = (1 + x) ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  apply sub_le_iff_le_add.mp
  by_cases hsign : 0 ≤ (1 + x) ^ j - smoothMu d φ * x ^ (j + 1)
  · let δ := (1 + x) ^ j - smoothMu d φ * x ^ (j + 1)
    change δ ≤ smoothLambda d φ
    calc
      δ = 1 * δ := (one_mul _).symm
      _ ≤ (1 + x) ^ (d - j) * δ :=
        mul_le_mul_of_nonneg_right (one_le_pow₀ hbase) hsign
      _ ≤ (1 + x) ^ d - smoothMu d φ * x ^ (d + 1) := by
        dsimp only [δ]
        rw [mul_sub, hsplit]
        have h := mul_le_mul_of_nonneg_left hpow hμ
        linarith only [h]
      _ ≤ _ := pow_add_one_sub_le_smoothLambda hφ he hx
  · exact (le_of_not_ge hsign).trans (smoothLambda_pos d hφpos).le

/-- Let `d` be a natural degree bound and `j ≤ d` a natural monomial index. Let `φ > 1` satisfy
`φ^(d+1) = (1+φ)^d`; this forces `d > 0`, since `d = 0` would give `φ = 1`. For natural comparison
and incumbent loads `y` and `z`, the monomial bound is
`y * (z + 1)^j ≤ smoothLambda d φ * y^(j+1) + smoothMu d φ * z^(j+1)`. -/
theorem nat_monomial_smoothness {d j : ℕ} {φ : ℝ} (hj : j ≤ d)
    (hφ : 1 < φ) (he : φ ^ (d + 1) = (1 + φ) ^ d) (y z : ℕ) :
    (y : ℝ) * ((z : ℝ) + 1) ^ j ≤
      smoothLambda d φ * (y : ℝ) ^ (j + 1) + smoothMu d φ * (z : ℝ) ^ (j + 1) := by
  have hφ0 : 0 ≤ φ := by linarith
  have hμ : 0 ≤ smoothMu d φ := (smoothMu_mem_Ico d hφ0).1
  by_cases h : y = 0
  · subst y
    simpa only [Nat.cast_zero, zero_mul, zero_pow (Nat.succ_ne_zero j), mul_zero, zero_add]
      using mul_nonneg hμ (pow_nonneg (Nat.cast_nonneg z) (j + 1))
  have hy : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have hy0 : (0 : ℝ) < y := by linarith
  let x : ℝ := (z : ℝ) / y
  have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hy0.le
  have hyx : (y : ℝ) * x = (z : ℝ) := by dsimp only [x]; field_simp
  have hz : (z : ℝ) + y = y * (1 + x) := by rw [mul_add, mul_one, hyx]; ring
  calc
    _ ≤ (y : ℝ) * ((z : ℝ) + y) ^ j := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) hy0.le
    _ = (y : ℝ) ^ (j + 1) * (1 + x) ^ j := by rw [hz, mul_pow, pow_succ']; ring
    _ ≤ (y : ℝ) ^ (j + 1) * (smoothLambda d φ + smoothMu d φ * x ^ (j + 1)) :=
      mul_le_mul_of_nonneg_left (monomial_le_smoothCoefficients hj hφ he hx)
        (pow_nonneg hy0.le _)
    _ = _ := by
      rw [mul_add, mul_left_comm ((y : ℝ) ^ (j + 1)) (smoothMu d φ), ← mul_pow, hyx]
      ring

private theorem polynomial_load_le {d : ℕ} {φ : ℝ} (hφ : 1 < φ)
    (he : φ ^ (d + 1) = (1 + φ) ^ d) (a : Fin (d + 1) → ℝ) (ha : ∀ j, 0 ≤ a j) (y z : ℕ) :
    (y : ℝ) * (∑ j, a j * ((z : ℝ) + 1) ^ j.val) ≤
      smoothLambda d φ * ((y : ℝ) * (∑ j, a j * (y : ℝ) ^ j.val)) +
      smoothMu d φ * ((z : ℝ) * (∑ j, a j * (z : ℝ) ^ j.val)) := by
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  calc
    _ = a j * ((y : ℝ) * ((z : ℝ) + 1) ^ j.val) := by ring
    _ ≤ a j * (smoothLambda d φ * (y : ℝ) ^ (j.val + 1) +
        smoothMu d φ * (z : ℝ) ^ (j.val + 1)) :=
      mul_le_mul_of_nonneg_left (nat_monomial_smoothness (Nat.le_of_lt_succ j.isLt)
        hφ he y z) (ha j)
    _ = _ := by rw [pow_succ' (y : ℝ), pow_succ' (z : ℝ)]; ring

section Game

variable {ι R : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [DecidableEq R]
variable (G : CongestionGame ι R S)

/-- Consider an unweighted atomic congestion game with finitely many players and resources,
and delays that are polynomials of degree at most the natural number `d` with nonnegative
coefficients. Let `φ > 1` satisfy `φ^(d+1) = (1+φ)^d`; this forces `d > 0`, since `d = 0`
would give `φ = 1`. Then the cost game is `(smoothLambda d φ, smoothMu d φ)`-smooth. -/
theorem isSmooth_of_polynomial [Finite R] {d : ℕ} {φ : ℝ} (hφ : 1 < φ)
    (he : φ ^ (d + 1) = (1 + φ) ^ d) (a : R → Fin (d + 1) → ℝ) (ha : ∀ e j, 0 ≤ a e j)
    (hdelay : ∀ e n, G.delay e n = ∑ j, a e j * (n : ℝ) ^ j.val) :
    IsSmooth G.cost (smoothLambda d φ) (smoothMu d φ) := by
  cases nonempty_fintype R
  have hmono (e : R) : Monotone (G.delay e) := by
    intro x y h
    rw [hdelay, hdelay]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (ha e j)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h) _
  intro s t
  have hdev : ∑ i, G.cost i (Function.update s i (t i)) ≤
      ∑ e, (G.load t e : ℝ) * G.delay e (G.load s e + 1) := by
    calc
      _ ≤ ∑ i, ∑ e ∈ G.uses i (t i), G.delay e (G.load s e + 1) := by
        refine sum_le_sum fun i _ => ?_
        simp only [CongestionGame.cost, Function.update_self]
        exact sum_le_sum fun e _ => hmono e (AffineCongestionGame.load_update_le G s i (t i) e)
      _ = _ := AffineCongestionGame.sum_sum_uses (fun i => G.uses i (t i)) _
  have hC (u : ∀ i, S i) : socialCost G.cost u = ∑ e, (G.load u e : ℝ) * G.delay e (G.load u e) :=
    AffineCongestionGame.sum_sum_uses (fun i => G.uses i (u i)) _
  rw [hC s, hC t, mul_sum, mul_sum, ← sum_add_distrib]
  refine hdev.trans (sum_le_sum fun e _ => ?_)
  simpa only [hdelay, Nat.cast_add, Nat.cast_one] using
    polynomial_load_le hφ he (a e) (ha e) (G.load t e) (G.load s e)

omit [DecidableEq ι] in
/-- In a congestion game with polynomial delays and nonnegative coefficients, the social
cost of every profile is nonnegative. -/
theorem socialCost_nonneg_of_polynomial {d : ℕ} (a : R → Fin (d + 1) → ℝ)
    (ha : ∀ e j, 0 ≤ a e j) (hdelay : ∀ e n, G.delay e n = ∑ j, a e j * (n : ℝ) ^ j.val)
    (s : ∀ i, S i) : 0 ≤ socialCost G.cost s := by
  simp only [socialCost, CongestionGame.cost, hdelay]
  exact sum_nonneg fun i _ => sum_nonneg fun e _ =>
    sum_nonneg fun j _ => mul_nonneg (ha e j) (pow_nonneg (Nat.cast_nonneg _) _)

private theorem le_rootPower_mul {d : ℕ} {φ x y : ℝ} (hφ : 1 < φ)
    (h : (1 - smoothMu d φ) * x ≤ smoothLambda d φ * y) : x ≤ φ ^ (d + 1) * y := by
  have hφ0 : 0 ≤ φ := by linarith
  have hp : 0 < 1 - smoothMu d φ := sub_pos.mpr (smoothMu_mem_Ico d hφ0).2
  have h' : (1 - smoothMu d φ) * x ≤ (1 - smoothMu d φ) * (φ ^ (d + 1) * y) := by
    simpa only [smoothLambda, mul_assoc] using h
  exact (mul_le_mul_iff_of_pos_left hp).mp h'

/-- Consider an unweighted atomic congestion game with finitely many players and resources,
and delays that are polynomials of degree at most the natural number `d` with nonnegative
coefficients. Let `φ > 1` satisfy `φ^(d+1) = (1+φ)^d`; this forces `d > 0`, since `d = 0`
would give `φ = 1`. Then every pure Nash equilibrium `s` has social cost at most `φ^(d+1)`
times the social cost of every profile `t`. -/
theorem socialCost_le_of_isPureNash_of_polynomial [Finite R] {d : ℕ} {φ : ℝ}
    (hφ : 1 < φ) (he : φ ^ (d + 1) = (1 + φ) ^ d)
    (a : R → Fin (d + 1) → ℝ) (ha : ∀ e j, 0 ≤ a e j)
    (hdelay : ∀ e n, G.delay e n = ∑ j, a e j * (n : ℝ) ^ j.val)
    {s : ∀ i, S i} (hs : IsPureNash G.cost s) (t : ∀ i, S i) :
    socialCost G.cost s ≤ φ ^ (d + 1) * socialCost G.cost t := by
  have hdev : socialCost G.cost s ≤ ∑ i, G.cost i (Function.update s i (t i)) :=
    sum_le_sum fun i _ => hs i (t i)
  have hsm := isSmooth_of_polynomial G hφ he a ha hdelay s t
  apply le_rootPower_mul (d := d) hφ
  linarith only [hdev, hsm]

/-- Consider an unweighted atomic congestion game with finitely many players, resources, and
strategies per player, and delays that are polynomials of degree at most the natural number `d`
with nonnegative coefficients. Let `φ > 1` satisfy `φ^(d+1) = (1+φ)^d`; this forces `d > 0`,
since `d = 0` would give `φ = 1`. Then every exact coarse correlated equilibrium has expected
social cost at most `φ^(d+1)` times the social cost of every profile. -/
theorem expected_socialCost_le_of_isCoarseCorrelatedEq_of_polynomial [Finite R]
    [∀ i, Fintype (S i)] {d : ℕ} {φ : ℝ}
    (hφ : 1 < φ) (he : φ ^ (d + 1) = (1 + φ) ^ d)
    (a : R → Fin (d + 1) → ℝ) (ha : ∀ e j, 0 ≤ a e j)
    (hdelay : ∀ e n, G.delay e n = ∑ j, a e j * (n : ℝ) ^ j.val)
    {σ : (∀ i, S i) → ℝ} (hσ : IsCoarseCorrelatedEq G.cost σ 0) (t : ∀ i, S i) :
    ∑ s, σ s * socialCost G.cost s ≤ φ ^ (d + 1) * socialCost G.cost t := by
  have h := (isSmooth_of_polynomial G hφ he a ha hdelay).expected_socialCost_le hσ t
  apply le_rootPower_mul (d := d) hφ
  simpa only [mul_zero, add_zero] using h

/-- If `d > 0` and `φ > 1` satisfies `φ^(d+1) = (1+φ)^d`, then
`φ^(d+1) ≤ (d + 1)^(d + 1)`. -/
theorem polynomialRoot_pow_le {d : ℕ} {φ : ℝ} (hd : 0 < d) (hφ : 1 < φ)
    (he : φ ^ (d + 1) = (1 + φ) ^ d) : φ ^ (d + 1) ≤ ((d : ℝ) + 1) ^ (d + 1) :=
  pow_le_pow_left₀ (by linarith) (polynomialRoot_le hd hφ he) _

/-- In a finite-player, finite-resource unweighted atomic congestion game with latency
polynomials of degree at most `d > 0` and nonnegative coefficients, every pure Nash
equilibrium has social cost at most `(d+1)^(d+1)` times the cost of every profile. -/
theorem socialCost_le_degreeFactor_of_isPureNash [Finite R] {d : ℕ} (hd : 0 < d)
    (a : R → Fin (d + 1) → ℝ) (ha : ∀ e j, 0 ≤ a e j)
    (hdelay : ∀ e n, G.delay e n = ∑ j, a e j * (n : ℝ) ^ j.val)
    {s : ∀ i, S i} (hs : IsPureNash G.cost s) (t : ∀ i, S i) :
    socialCost G.cost s ≤ ((d : ℝ) + 1) ^ (d + 1) * socialCost G.cost t := by
  obtain ⟨φ, ⟨hφ, he⟩, _⟩ := existsUnique_polynomialRoot d hd
  exact (socialCost_le_of_isPureNash_of_polynomial G hφ he a ha hdelay hs t).trans
    (mul_le_mul_of_nonneg_right (polynomialRoot_pow_le hd hφ he)
      (socialCost_nonneg_of_polynomial G a ha hdelay t))

/-- In an unweighted atomic congestion game with finitely many players, resources and strategies
per player, assume all latency polynomials have degree at most `d > 0` and nonnegative
coefficients. Every exact coarse correlated equilibrium has expected social cost at most
`(d+1)^(d+1)` times the social cost of every profile. -/
theorem expected_socialCost_le_degreeFactor_of_isCoarseCorrelatedEq [Finite R]
    [∀ i, Fintype (S i)] {d : ℕ} (hd : 0 < d)
    (a : R → Fin (d + 1) → ℝ) (ha : ∀ e j, 0 ≤ a e j)
    (hdelay : ∀ e n, G.delay e n = ∑ j, a e j * (n : ℝ) ^ j.val)
    {σ : (∀ i, S i) → ℝ} (hσ : IsCoarseCorrelatedEq G.cost σ 0) (t : ∀ i, S i) :
    ∑ s, σ s * socialCost G.cost s ≤ ((d : ℝ) + 1) ^ (d + 1) * socialCost G.cost t := by
  obtain ⟨φ, ⟨hφ, he⟩, _⟩ := existsUnique_polynomialRoot d hd
  exact (expected_socialCost_le_of_isCoarseCorrelatedEq_of_polynomial G hφ he a ha hdelay
    hσ t).trans (mul_le_mul_of_nonneg_right (polynomialRoot_pow_le hd hφ he)
      (socialCost_nonneg_of_polynomial G a ha hdelay t))

end Game

end MathlibExt.GameTheory.PolynomialCongestionGame
