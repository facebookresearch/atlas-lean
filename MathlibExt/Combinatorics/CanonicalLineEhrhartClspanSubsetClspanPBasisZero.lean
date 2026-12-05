/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import MathlibExt.Combinatorics.CanonicalLineInterlacing
import Mathlib

/-!
# CL-spans of SNN CL-polynomials

The CL-span is the real convex hull of roots lying on the canonical line. For a polynomial
that is both CL and SNN, it is contained in the CL-span of the zeroth symmetric basis
polynomial of the same degree.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Section 2 and Theorem 4.
-/

namespace MetaMathlibExt

open scoped BigOperators
open Filter Polynomial Set

@[expose] public noncomputable section

/-- **CL-span.** The CL-span of a complex polynomial $f$ is the convex hull, in $\mathbb{C}$
viewed as a real vector space, of the set of roots of $f$ lying on the canonical line, the line
of complex numbers with real part $-1/2$. Here the zero polynomial is regarded as having no
roots, so its CL-span is empty.

When nonempty, the CL-span is an interval of the canonical line.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Section 2 (definition of `clspan`).
-/
public def clspan (f : Polynomial ℂ) : Set ℂ :=
  convexHull ℝ {z | z ∈ f.roots ∧ z ∈ canonicalLine}

private theorem basis_phase_bound (d j : ℕ) (hj : j ≤ d) (t : ℝ) (ht : 0 < t) :
    |∑ i ∈ Finset.range d,
      Real.arctan (((d : ℝ) - j - i - 1 / 2) / t)| ≤
        ∑ i ∈ Finset.range d, Real.arctan (((i : ℝ) + 1 / 2) / t) := by
  have hj' : (j : ℝ) ≤ d := by exact_mod_cast hj
  have hupper : (∑ i ∈ Finset.range d,
      Real.arctan (((d : ℝ) - j - i - 1 / 2) / t)) ≤
      ∑ i ∈ Finset.range d, Real.arctan (((d : ℝ) - i - 1 / 2) / t) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Real.arctan_strictMono.monotone
    apply div_le_div_of_nonneg_right _ ht.le
    have : (0 : ℝ) ≤ j := by positivity
    linarith
  have hreverse : (∑ i ∈ Finset.range d,
      Real.arctan (((d : ℝ) - i - 1 / 2) / t)) =
      ∑ i ∈ Finset.range d, Real.arctan (((i : ℝ) + 1 / 2) / t) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have he : ((d - 1 - i : ℕ) : ℝ) = (d : ℝ) - 1 - i := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      norm_num
    rw [he]
    congr 2
    ring
  have hlower : -(∑ i ∈ Finset.range d,
      Real.arctan (((i : ℝ) + 1 / 2) / t)) ≤
      ∑ i ∈ Finset.range d, Real.arctan (((d : ℝ) - j - i - 1 / 2) / t) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Real.arctan_neg, ← neg_div]
    apply Real.arctan_strictMono.monotone
    apply div_le_div_of_nonneg_right _ ht.le
    linarith
  exact abs_le.mpr ⟨hlower, hreverse ▸ hupper⟩

private theorem model_phase_lt (d : ℕ) (hd : 0 < d) (t T : ℝ)
    (hT : 0 < T) (ht : T < t)
    (hphase : (∑ i ∈ Finset.range d,
      Real.arctan (((i : ℝ) + 1 / 2) / T)) = Real.pi / 2) :
    (∑ i ∈ Finset.range d, Real.arctan (((i : ℝ) + 1 / 2) / t)) < Real.pi / 2 := by
  rw [← hphase]
  apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hd.ne')
  intro i hi
  apply Real.arctan_strictMono
  exact div_lt_div_of_pos_left (by positivity) hT ht

private theorem factor_polar (s t : ℝ) (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ (t : ℂ) - (s : ℂ) * Complex.I =
      (r : ℂ) * Complex.exp ((-Real.arctan (s / t) : ℝ) * Complex.I) := by
  let θ := Real.arctan (s / t)
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have htan : Real.sin θ / Real.cos θ = s / t := by
    rw [← Real.tan_eq_sin_div_cos]
    exact Real.tan_arctan _
  refine ⟨t / Real.cos θ, div_pos ht hc, ?_⟩
  change (t : ℂ) - (s : ℂ) * Complex.I =
    ((t / Real.cos θ : ℝ) : ℂ) * Complex.exp ((-θ : ℝ) * Complex.I)
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · suffices t = t / Real.cos θ * Real.cos θ by
      simpa [-Complex.ofReal_cos, -Complex.ofReal_sin, Complex.mul_re, Complex.mul_im]
        using this
    exact (div_mul_cancel₀ _ hc.ne').symm
  · suffices s = t / Real.cos θ * Real.sin θ by
      simpa [-Complex.ofReal_cos, -Complex.ofReal_sin, Complex.mul_re, Complex.mul_im]
        using this
    field_simp at htan ⊢
    nlinarith

private theorem rotated_basis_re_pos (d j : ℕ) (hj : j ≤ d) (t : ℝ) (ht : 0 < t)
    (hphase : (∑ i ∈ Finset.range d,
      Real.arctan (((i : ℝ) + 1 / 2) / t)) < Real.pi / 2) :
    0 < ((-Complex.I) ^ d * (bBasis d j).eval ⟨-(1 / 2), t⟩).re := by
  classical
  let s (i : ℕ) : ℝ := (d : ℝ) - j - i - 1 / 2
  let r (i : ℕ) : ℝ := (factor_polar (s i) t ht).choose
  have hr (i : ℕ) : 0 < r i := (factor_polar (s i) t ht).choose_spec.1
  have he (i : ℕ) : (t : ℂ) - (s i : ℂ) * Complex.I =
      (r i : ℂ) * Complex.exp ((-Real.arctan (s i / t) : ℝ) * Complex.I) :=
    (factor_polar (s i) t ht).choose_spec.2
  have hprod : (-Complex.I) ^ d * (bBasis d j).eval ⟨-(1 / 2), t⟩ =
      ∏ i ∈ Finset.range d, ((t : ℂ) - (s i : ℂ) * Complex.I) := by
    simp only [bBasis, eval_prod, eval_add, eval_X, eval_C]
    rw [show (-Complex.I) ^ d =
      ∏ _i ∈ Finset.range d, (-Complex.I) by simp, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    apply Complex.ext <;>
      simp [s, Complex.mul_re, Complex.mul_im]
    ring
  let φ : ℝ := ∑ i ∈ Finset.range d, Real.arctan (s i / t)
  have hφ : |φ| < Real.pi / 2 :=
    lt_of_le_of_lt (basis_phase_bound d j hj t ht) hphase
  have heval : (-Complex.I) ^ d * (bBasis d j).eval ⟨-(1 / 2), t⟩ =
      ((∏ i ∈ Finset.range d, r i : ℝ) : ℂ) * Complex.exp ((-φ : ℝ) * Complex.I) := by
    rw [hprod]
    simp_rw [he]
    rw [Finset.prod_mul_distrib]
    congr 1
    · simp
    · rw [← Complex.exp_sum]
      congr 1
      simp only [Complex.ofReal_neg, Finset.sum_neg_distrib, ← Finset.sum_mul]
      congr 2
      exact (Complex.ofReal_sum _ _).symm
  rw [heval, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos : 0 < Real.cos (-φ) := Real.cos_pos_of_mem_Ioo (by
    rcases abs_lt.mp hφ with ⟨hl, hu⟩
    constructor <;> linarith)
  simpa [-Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_prod] using
    mul_pos (Finset.prod_pos (s := Finset.range d) fun i hi => hr i) hcos

private theorem one_sub_pow_coeff (m j : ℕ) :
    PowerSeries.coeff j ((1 - PowerSeries.X : PowerSeries ℂ) ^ m) =
      (-1 : ℂ) ^ j * (m.choose j : ℂ) := by
  have hp : (1 - X : Polynomial ℂ) ^ m =
      C ((-1 : ℂ) ^ m) * (X + C (-1)) ^ m := by
    rw [show C ((-1 : ℂ) ^ m) = (C (-1)) ^ m by simp, ← mul_pow]
    congr 1
    simp [sub_eq_add_neg]
  have he : (1 - PowerSeries.X : PowerSeries ℂ) ^ m =
      ((1 - X : Polynomial ℂ) ^ m : Polynomial ℂ) := by simp
  rw [he, Polynomial.coeff_coe, hp, coeff_C_mul, coeff_X_add_C_pow]
  by_cases hj : j ≤ m
  · have hm : (-1 : ℂ) ^ m = (-1) ^ j * (-1) ^ (m - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    have hsq : (-1 : ℂ) ^ (m - j) * (-1) ^ (m - j) = 1 := by
      rw [← mul_pow]
      simp
    rw [hm, mul_assoc, ← mul_assoc ((-1 : ℂ) ^ (m - j)), hsq, one_mul]
  · simp [Nat.choose_eq_zero_of_lt (by omega : m < j)]

private theorem hstar_series_coeff (f : Polynomial ℂ) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X) ^ (f.natDegree + 1) *
      PowerSeries.mk (fun k => f.eval (k : ℂ))) = hStarCoeff f n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by simpa using Finset.mem_range.mp hj
  simp only [one_sub_pow_coeff, PowerSeries.coeff_mk]
  rw [Nat.cast_sub hj']

private theorem eval_eq_hstar_choose (f : Polynomial ℂ) (n : ℕ) :
    f.eval (n : ℂ) = ∑ i ∈ Finset.range (n + 1),
      hStarCoeff f i * ((f.natDegree + n - i).choose f.natDegree : ℂ) := by
  let F : PowerSeries ℂ := PowerSeries.mk (fun k => f.eval (k : ℂ))
  let H : PowerSeries ℂ := (1 - PowerSeries.X) ^ (f.natDegree + 1) * F
  have he : F = H * PowerSeries.mk (fun k => ((f.natDegree + k).choose f.natDegree : ℂ)) := by
    dsimp [H]
    rw [mul_right_comm, mul_comm ((1 - PowerSeries.X) ^ (f.natDegree + 1)),
      PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℂ f.natDegree, one_mul]
  have hn := congrArg (PowerSeries.coeff n) he
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hn
  simp only [F, PowerSeries.coeff_mk] at hn
  refine hn.trans ?_
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by simpa using Finset.mem_range.mp hi
  change PowerSeries.coeff i H * _ = _
  rw [show PowerSeries.coeff i H = hStarCoeff f i from hstar_series_coeff f i,
    Nat.add_sub_assoc hi']

private theorem basis_eval_nat (d i n : ℕ) (hi : i ≤ d) :
    (bBasis d i).eval (n : ℂ) =
      (d.factorial : ℂ) * ((d + n - i).choose d : ℂ) := by
  have hidx : i ≤ d + n := by omega
  have hk : ((d + n - i : ℕ) : ℂ) = (d : ℂ) + n - i := by
    rw [Nat.cast_sub hidx, Nat.cast_add]
  rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
    ← descPochhammer_eval_eq_descFactorial ℂ, descPochhammer_eval_eq_prod_range]
  simp only [bBasis, eval_prod, eval_add, eval_X, eval_C, Int.cast_sub, Int.cast_natCast, hk]
  apply Finset.prod_congr rfl
  intro j hj
  ring

private theorem hstar_basis_expansion (f : Polynomial ℂ) :
    f = ∑ i ∈ Finset.range (f.natDegree + 1),
      C (hStarCoeff f i / (f.natDegree.factorial : ℂ)) * bBasis f.natDegree i := by
  classical
  let d := f.natDegree
  let g : Polynomial ℂ := ∑ i ∈ Finset.range (d + 1),
    C (hStarCoeff f i / (d.factorial : ℂ)) * bBasis d i
  have hdeg : g.natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    refine (natDegree_mul_le).trans ?_
    simp only [natDegree_C, zero_add]
    unfold bBasis
    rw [natDegree_prod_of_monic _ _ (fun i hi => monic_X_add_C _)]
    simp only [natDegree_X_add_C]
    simp
  apply eq_of_natDegree_lt_card_of_eval_eq f g
    (f := fun i : Fin (d + 1) => (i.val : ℂ))
  · intro i j h
    apply Fin.ext
    change (i.val : ℂ) = (j.val : ℂ) at h
    exact_mod_cast h
  · intro n
    have hn : n.val ≤ d := by omega
    have hfac : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
    change f.eval (n.val : ℂ) = g.eval (n.val : ℂ)
    calc
      f.eval (n.val : ℂ) = ∑ i ∈ Finset.range (n.val + 1),
          hStarCoeff f i * ((d + n.val - i).choose d : ℂ) := eval_eq_hstar_choose f n.val
      _ = ∑ i ∈ Finset.range (d + 1),
          hStarCoeff f i * ((d + n.val - i).choose d : ℂ) := by
        apply Finset.sum_subset (Finset.range_mono (by omega : n.val + 1 ≤ d + 1))
        intro i hi hin
        have hi' : i ≤ d := by simpa using Finset.mem_range.mp hi
        have hn' : n.val < i := by simpa using hin
        simp [Nat.choose_eq_zero_of_lt (by omega : d + n.val - i < d)]
      _ = g.eval (n.val : ℂ) := by
        dsimp only [g]
        simp only [eval_finsetSum, eval_mul, eval_C]
        apply Finset.sum_congr rfl
        intro i hi
        rw [basis_eval_nat d i n.val (by simpa using Finset.mem_range.mp hi)]
        field_simp
  · simpa [d] using (show max f.natDegree g.natDegree < d + 1 by omega)

private theorem snn_positive_coeff (f : Polynomial ℂ) (hf : IsSNN f) :
    ∃ i ≤ f.natDegree, 0 < (hStarCoeff f i).re := by
  by_contra h
  push Not at h
  apply hf.1
  rw [hstar_basis_expansion f]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : i ≤ f.natDegree := by simpa using Finset.mem_range.mp hi
  have hc : hStarCoeff f i = 0 := by
    apply Complex.ext
    · exact le_antisymm (h i hi') (hf.2 i hi').1
    · exact (hf.2 i hi').2
  simp [hc]

private theorem snn_rotated_eval_re_pos (f : Polynomial ℂ) (hf : IsSNN f)
    (t : ℝ) (ht : 0 < t)
    (hphase : (∑ i ∈ Finset.range f.natDegree,
      Real.arctan (((i : ℝ) + 1 / 2) / t)) < Real.pi / 2) :
    0 < ((-Complex.I) ^ f.natDegree * f.eval ⟨-(1 / 2), t⟩).re := by
  have hfac : (0 : ℝ) < f.natDegree.factorial := by positivity
  have hc (i : ℕ) (hi : i ≤ f.natDegree) :
      hStarCoeff f i / (f.natDegree.factorial : ℂ) =
      (((hStarCoeff f i).re / (f.natDegree.factorial : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    congr 1
    apply Complex.ext <;> simp [(hf.2 i hi).2]
  have he := congrArg (fun p : Polynomial ℂ => p.eval ⟨-(1 / 2), t⟩)
    (hstar_basis_expansion f)
  simp only [eval_finsetSum, eval_mul, eval_C] at he
  rw [he, Finset.mul_sum]
  change 0 < Complex.reAddGroupHom (∑ i ∈ Finset.range (f.natDegree + 1),
    (-Complex.I) ^ f.natDegree *
      (hStarCoeff f i / (f.natDegree.factorial : ℂ) *
        (bBasis f.natDegree i).eval ⟨-(1 / 2), t⟩))
  rw [map_sum]
  apply Finset.sum_pos'
  · intro i hi
    have hi' : i ≤ f.natDegree := by simpa using Finset.mem_range.mp hi
    rw [hc i hi', mul_left_comm]
    change 0 ≤ (((((hStarCoeff f i).re / (f.natDegree.factorial : ℝ) : ℝ) : ℂ) *
      ((-Complex.I) ^ f.natDegree * (bBasis f.natDegree i).eval ⟨-(1 / 2), t⟩))).re
    simpa only [Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using
      mul_nonneg (div_nonneg (hf.2 i hi').1 hfac.le)
        (rotated_basis_re_pos f.natDegree i hi' t ht hphase).le
  · obtain ⟨i, hi, hpos⟩ := snn_positive_coeff f hf
    refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    rw [hc i hi, mul_left_comm]
    change 0 < (((((hStarCoeff f i).re / (f.natDegree.factorial : ℝ) : ℝ) : ℂ) *
      ((-Complex.I) ^ f.natDegree * (bBasis f.natDegree i).eval ⟨-(1 / 2), t⟩))).re
    simpa only [Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using
      mul_pos (div_pos hpos hfac) (rotated_basis_re_pos f.natDegree i hi t ht hphase)

private theorem cl_eval_conj (f : Polynomial ℂ) (hf : IsCL f) (z : ℂ) :
    f.eval ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f.eval z) := by
  have hq (cs : List ℝ) : (clQuadraticProduct cs).eval ((starRingEnd ℂ) z) =
      (starRingEnd ℂ) ((clQuadraticProduct cs).eval z) := by
    induction cs with
    | nil => simp [clQuadraticProduct]
    | cons c cs ih =>
      change ((X ^ 2 + X + C (c : ℂ)) * clQuadraticProduct cs).eval ((starRingEnd ℂ) z) =
        (starRingEnd ℂ) (((X ^ 2 + X + C (c : ℂ)) * clQuadraticProduct cs).eval z)
      simp [ih]
  obtain ⟨a, cs, ha, hcs, hfactor⟩ := hf
  split at hfactor
  · obtain ⟨hfactor, hlen⟩ := hfactor
    rw [hfactor]
    simp [hq]
  · obtain ⟨hfactor, hlen⟩ := hfactor
    have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ _
    rw [hfactor]
    simp [hq, htwo]

private theorem basis_eval_conj (d i : ℕ) (z : ℂ) :
    (bBasis d i).eval ((starRingEnd ℂ) z) = (starRingEnd ℂ) ((bBasis d i).eval z) := by
  simp [bBasis, eval_prod]

private theorem mem_clspan_of_height (g : Polynomial ℂ) (hg : g ≠ 0) (T : ℝ)
    (hT : 0 < T) (hplus : g.IsRoot ⟨-(1 / 2), T⟩)
    (hminus : g.IsRoot ⟨-(1 / 2), -T⟩) (z : ℂ)
    (hz : z ∈ canonicalLine) (hheight : |z.im| ≤ T) : z ∈ clspan g := by
  let a : ℝ := (T - z.im) / (2 * T)
  let b : ℝ := (T + z.im) / (2 * T)
  have ha : 0 ≤ a := div_nonneg (by linarith [(abs_le.mp hheight).2]) (by positivity)
  have hb : 0 ≤ b := div_nonneg (by linarith [(abs_le.mp hheight).1]) (by positivity)
  have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
  have hp : (⟨-(1 / 2), T⟩ : ℂ) ∈ clspan g :=
    subset_convexHull ℝ _ ⟨(mem_roots hg).mpr hplus, rfl⟩
  have hm : (⟨-(1 / 2), -T⟩ : ℂ) ∈ clspan g :=
    subset_convexHull ℝ _ ⟨(mem_roots hg).mpr hminus, rfl⟩
  have h := (convex_convexHull ℝ _) hm hp ha hb hab
  have he : a • (⟨-(1 / 2), -T⟩ : ℂ) + b • (⟨-(1 / 2), T⟩ : ℂ) = z := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
      rw [show z.re = -(1 / 2 : ℝ) from hz]
      dsimp [a, b]
      field_simp
      ring
    · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
      dsimp [a, b]
      field_simp
      ring
  exact he ▸ h

private theorem snn_root_height_bound (f : Polynomial ℂ) (hcl : IsCL f)
    (hsnn : IsSNN f) (T : ℝ) (hT : 0 < T)
    (hphase : (∑ i ∈ Finset.range f.natDegree,
      Real.arctan (((i : ℝ) + 1 / 2) / T)) = Real.pi / 2)
    (hd : 0 < f.natDegree) (z : ℂ) (hz : z ∈ canonicalLine)
    (hroot : f.IsRoot z) : |z.im| ≤ T := by
  by_contra h
  have hgt : T < |z.im| := lt_of_not_ge h
  rcases le_total 0 z.im with hsign | hsign
  · rw [abs_of_nonneg hsign] at hgt
    have he : z = (⟨-(1 / 2), z.im⟩ : ℂ) := Complex.ext hz rfl
    have hpos := snn_rotated_eval_re_pos f hsnn z.im (lt_trans hT hgt)
      (model_phase_lt f.natDegree hd z.im T hT hgt hphase)
    rw [← he, hroot] at hpos
    simp at hpos
  · rw [abs_of_nonpos hsign] at hgt
    have he : (starRingEnd ℂ) z = (⟨-(1 / 2), -z.im⟩ : ℂ) := by
      apply Complex.ext <;> simp [show z.re = -(1 / 2 : ℝ) from hz]
    have hroot' : f.eval ((starRingEnd ℂ) z) = 0 := by rw [cl_eval_conj f hcl z, hroot]; simp
    have hpos := snn_rotated_eval_re_pos f hsnn (-z.im) (lt_trans hT hgt)
      (model_phase_lt f.natDegree hd (-z.im) T hT hgt hphase)
    rw [← he, hroot'] at hpos
    simp at hpos

/-- **CL-span bound for SNN CL-polynomials.** Let $f$ be a complex polynomial of degree $d$ that
is both a CL-polynomial and an SNN polynomial. Then the CL-span of $f$ is contained in the
CL-span of the symmetric basis polynomial $p^d_0$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Theorem 4.
-/
public theorem clspan_subset_clspan_pBasis_zero (f : Polynomial ℂ) (hcl : IsCL f)
    (hsnn : IsSNN f) : clspan f ⊆ clspan (pBasis f.natDegree 0)
    := by
  by_cases hzero : f.natDegree = 0
  · have he : clspan f = ∅ := by
      rw [clspan, eq_C_of_natDegree_eq_zero hzero]
      simp
    rw [he]
    exact Set.empty_subset _
  by_cases hone : f.natDegree = 1
  · obtain ⟨a, cs, ha, hcs, hfactor⟩ := hcl
    rw [hone] at hfactor
    norm_num at hfactor
    obtain ⟨hf, rfl⟩ := hfactor
    have hf' : f = C (a : ℂ) * (2 * X + 1) := by
      simpa [clQuadraticProduct] using hf
    have hp : pBasis 1 0 = (2 * X + 1 : Polynomial ℂ) := by
      norm_num [pBasis, bBasis, Finset.prod_range_succ]
      ring
    rw [hone, hp, hf']
    simp only [clspan, roots_C_mul _ (Complex.ofReal_ne_zero.mpr ha)]
    exact subset_rfl
  have hd : 2 ≤ f.natDegree := by omega
  obtain ⟨T, hT, hplus, hphase, _⟩ := pBasis_zero_maximal_root_height f.natDegree hd
  have hgne : pBasis f.natDegree 0 ≠ 0 :=
    (pBasis_zero_interlaces_succ f.natDegree (by omega)).1
  have hminus : (pBasis f.natDegree 0).IsRoot ⟨-(1 / 2), -T⟩ := by
    have hpoint : (starRingEnd ℂ) (⟨-(1 / 2), T⟩ : ℂ) = ⟨-(1 / 2), -T⟩ := by
      apply Complex.ext <;> simp
    change (pBasis f.natDegree 0).eval ⟨-(1 / 2), -T⟩ = 0
    rw [← hpoint]
    have he : (pBasis f.natDegree 0).eval ((starRingEnd ℂ) (⟨-(1 / 2), T⟩ : ℂ)) =
        (starRingEnd ℂ) ((pBasis f.natDegree 0).eval ⟨-(1 / 2), T⟩) := by
      simp only [pBasis, ite_eq_right (by omega : ¬2 * 0 = f.natDegree), Nat.sub_zero,
        eval_add, basis_eval_conj, map_add]
    rw [he, hplus]
    simp
  apply convexHull_min ?_ (convex_convexHull ℝ _)
  intro z hz
  exact mem_clspan_of_height _ hgne T hT hplus hminus z hz.2
    (snn_root_height_bound f hcl hsnn T hT hphase (by omega) z hz.2
      ((mem_roots hsnn.1).mp hz.1))

end

end MetaMathlibExt
