/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Beltrami coefficients of planar differentials

The real differential `L` acts by `z ↦ a*z + b*conj z`. The ratio `b/a` measures
orientation only when `a ≠ 0`: complex conjugation itself has `a = 0`.
-/

@[expose] public section

noncomputable section

namespace Complex.Beltrami

open Complex
open scoped ComplexConjugate

/-- The complex-linear Wirtinger coefficient of a real differential `L` is
`(L(1) - i L(i))/2`.

Sources: Tu, Ta, Lu and Wang (2021), doi:10.1371/journal.pcbi.1009216, S2 Text, Eq. (S1). -/
def dz (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 - I * L I) / 2

/-- The conjugate-linear Wirtinger coefficient of a real differential `L` is
`(L(1) + i L(i))/2`.

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, S2 Text, Eq. (S1). -/
def dbar (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 + I * L I) / 2

/-- The Beltrami coefficient is the ratio `∂̄f/∂f` of the two Wirtinger coefficients.
For a point of a differentiable map, take `L = fderiv ℝ f z`. The classical coefficient
requires `dz L ≠ 0`; Lean's quotient takes the value zero otherwise.

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, Eqs. (3), (5). -/
def coefficient (L : ℂ →L[ℝ] ℂ) : ℂ := dbar L / dz L

/-- A real-linear differential `L` acts on `z` as `dz L * z + dbar L * conj z`.

Sources: Derived here from Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, S2 Text. -/
theorem apply_eq (L : ℂ →L[ℝ] ℂ) (z : ℂ) : L z = dz L * z + dbar L * conj z := by
  have hz : z.re • (1 : ℂ) + z.im • I = z := by simp [real_smul]
  calc
    L z = L (z.re • 1 + z.im • I) := congrArg L hz.symm
    _ = z.re • L 1 + z.im • L I := by rw [map_add, map_smul, map_smul]
    _ = _ := by
      apply Complex.ext <;>
        simp [dz, dbar, mul_re, mul_im] <;> ring

/-- A defined coefficient is zero precisely when the differential is multiplication by
its nonzero complex-linear coefficient, an orientation-preserving similarity.

Hypothesis: `dz L ≠ 0`.

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, Fig. 2 and S2 Text. -/
theorem coefficient_eq_zero_iff {L : ℂ →L[ℝ] ℂ} (ha : dz L ≠ 0) :
    coefficient L = 0 ↔ ∀ z, L z = dz L * z := by
  rw [coefficient, div_eq_zero_iff, or_iff_left ha]
  constructor
  · intro hb z
    simp [apply_eq L z, hb]
  · intro h
    have h1 := apply_eq L 1
    rw [h 1] at h1
    simpa using h1.symm

/-- The real Jacobian determinant of `L` is the difference `|∂f|² - |∂̄f|²`,
including when either coefficient vanishes.

Sources: Derived here from the Wirtinger derivatives in Tu et al. (2021),
doi:10.1371/journal.pcbi.1009216, Eqs. (3), (5). -/
theorem det_eq (L : ℂ →L[ℝ] ℂ) :
    L.toLinearMap.det = ‖dz L‖ ^ 2 - ‖dbar L‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp [LinearMap.toMatrix_apply, dz, dbar]
  ring

/-- The real Jacobian determinant equals `|∂f|² (1 - |μ|²)`.

Hypothesis: `dz L ≠ 0`.

Sources: Derived here from Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, Eq. (5). -/
theorem det_eq_mul_one_sub {L : ℂ →L[ℝ] ℂ} (ha : dz L ≠ 0) :
    L.toLinearMap.det = ‖dz L‖ ^ 2 * (1 - ‖coefficient L‖ ^ 2) := by
  rw [det_eq, coefficient, norm_div]
  field_simp [norm_ne_zero_iff.mpr ha]

/-- A real differential has positive determinant exactly when its Beltrami coefficient
is defined (`dz L ≠ 0`) and has magnitude strictly less than one.

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, Eq. (5) and Fig. 2;
nondegeneracy and the equivalence are derived here. -/
theorem det_pos_iff (L : ℂ →L[ℝ] ℂ) :
    0 < L.toLinearMap.det ↔ dz L ≠ 0 ∧ ‖coefficient L‖ < 1 := by
  by_cases ha : dz L = 0
  · simp [det_eq, ha]
  · rw [det_eq_mul_one_sub ha, mul_pos_iff_of_pos_left (sq_pos_of_pos (norm_pos_iff.mpr ha)),
      sub_pos, sq_lt_one_iff₀ (norm_nonneg _)]
    simp [ha]

/-- A planar differential reverses orientation exactly when `1 < |μ|`.

Hypothesis: `dz L ≠ 0`.

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, Fig. 2 and Eq. (5). -/
theorem det_neg_iff {L : ℂ →L[ℝ] ℂ} (ha : dz L ≠ 0) :
    L.toLinearMap.det < 0 ↔ 1 < ‖coefficient L‖ := by
  rw [det_eq_mul_one_sub ha]
  calc
    _ ↔ 1 - ‖coefficient L‖ ^ 2 < 0 := by
      constructor
      · intro h
        by_contra! hnonneg
        exact h.not_ge (mul_nonneg (sq_nonneg _) hnonneg)
      · exact mul_neg_of_pos_of_neg (sq_pos_of_pos (norm_pos_iff.mpr ha))
    _ ↔ _ := by rw [sub_neg, one_lt_sq_iff₀ (norm_nonneg _)]

/-- If `f` has strict real derivative `L` at `x`, `dz L ≠ 0` and `|μ| < 1`, an open
partial homeomorphism with underlying map `f` contains `x` in its source.

Hypotheses: `HasStrictFDerivAt f L x`, `dz L ≠ 0`, and `‖coefficient L‖ < 1`.

Sources: Derived here by the inverse function theorem from the sign criterion in
Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, Eqs. (3), (5). -/
theorem exists_local_inverse {f : ℂ → ℂ} {x : ℂ} {L : ℂ →L[ℝ] ℂ}
    (hf : HasStrictFDerivAt f L x) (ha : dz L ≠ 0) (hμ : ‖coefficient L‖ < 1) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, (e : ℂ → ℂ) = f ∧ x ∈ e.source := by
  let e := (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr
    ((det_pos_iff L).2 ⟨ha, hμ⟩).ne')).toContinuousLinearEquiv
  have he : (e : ℂ →L[ℝ] ℂ) = L := by
    ext1 z
    exact LinearMap.equivOfIsUnitDet_apply _ _
  have hf' : HasStrictFDerivAt f (e : ℂ →L[ℝ] ℂ) x := by rwa [he]
  exact ⟨hf'.toOpenPartialHomeomorph f, rfl, hf'.mem_toOpenPartialHomeomorph_source⟩

private theorem recover {L : ℂ →L[ℝ] ℂ} {a b : ℂ}
    (h : ∀ z, L z = a * z + b * conj z) : dz L = a ∧ dbar L = b := by
  constructor <;> apply Complex.ext <;>
    simp [dz, dbar, h, mul_re, mul_im] <;> ring

private theorem comp_parts (G F : ℂ →L[ℝ] ℂ) :
    dz (G.comp F) = dz G * dz F + dbar G * conj (dbar F) ∧
    dbar (G.comp F) = dz G * dbar F + dbar G * conj (dz F) := by
  apply recover
  intro z
  change G (F z) = _
  rw [apply_eq G (F z), apply_eq F z]
  simp only [map_add, map_mul, conj_conj]
  ring

/-- If the complex-linear parts of `F` and `G` are nonzero, the coefficient of `G ∘ F`
is `(μF + μG r)/(1 + conj(μF) μG r)` where `r = conj(∂F)/∂F`. For differentials of
functions, `G` is evaluated at the image point. The quotients on both sides are totalized.

Hypotheses: `dz F ≠ 0` and `dz G ≠ 0`.

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, S2 Text, Eq. (S2). -/
theorem coefficient_comp {G F : ℂ →L[ℝ] ℂ} (hF : dz F ≠ 0) (hG : dz G ≠ 0) :
    coefficient (G.comp F) =
      (coefficient F + coefficient G * (conj (dz F) / dz F)) /
        (1 + conj (coefficient F) * coefficient G * (conj (dz F) / dz F)) := by
  obtain ⟨ha, hb⟩ := comp_parts G F
  rw [coefficient, ha, hb, ← div_div_div_cancel_right₀ (mul_ne_zero hG hF)]
  congr 1 <;> simp only [coefficient, map_div₀] <;>
    field_simp [hF, hG, (map_ne_zero conj).2 hF]

/-- The dilatation of an orientation-preserving differential is `(1+|μ|)/(1-|μ|)`;
outside that domain the displayed real quotient is just a totalized expression.

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, S2 Text, Fig. A. -/
def dilatation (L : ℂ →L[ℝ] ℂ) : ℝ := (1 + ‖coefficient L‖) / (1 - ‖coefficient L‖)

private theorem dilatation_eq {L : ℂ →L[ℝ] ℂ} (h : 0 < L.toLinearMap.det) :
    dilatation L = (‖dz L‖ + ‖dbar L‖) ^ 2 / L.toLinearMap.det := by
  obtain ⟨ha, hμ⟩ := (det_pos_iff L).1 h
  have hn := norm_ne_zero_iff.mpr ha
  have hsub := (sub_pos.mpr hμ).ne'
  rw [coefficient, norm_div] at hsub
  rw [dilatation, coefficient, norm_div, div_eq_div_iff hsub h.ne', det_eq]
  field_simp [hn]
  ring

/-- Positive real Jacobians for `F` and `G` imply that their composite has defined
coefficient of norm below one and `K(G ∘ F) ≤ K(G) K(F)`.

Hypotheses: both real determinants are strictly positive.

Sources: Derived here from Tu et al. (2021), doi:10.1371/journal.pcbi.1009216,
S2 Text, Eq. (S2) and Fig. A. -/
theorem dilatation_comp_le {G F : ℂ →L[ℝ] ℂ} (hG : 0 < G.toLinearMap.det)
    (hF : 0 < F.toLinearMap.det) :
    (dz (G.comp F) ≠ 0 ∧ ‖coefficient (G.comp F)‖ < 1) ∧
      dilatation (G.comp F) ≤ dilatation G * dilatation F := by
  have hd : (G.comp F).toLinearMap.det = G.toLinearMap.det * F.toLinearMap.det :=
    LinearMap.det_comp _ _
  have hGF : 0 < (G.comp F).toLinearMap.det := hd ▸ mul_pos hG hF
  refine ⟨(det_pos_iff _).1 hGF, ?_⟩
  rw [dilatation_eq hGF, dilatation_eq hG, dilatation_eq hF, hd, div_mul_div_comm,
    div_le_div_iff_of_pos_right (mul_pos hG hF), ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  obtain ⟨ha, hb⟩ := comp_parts G F
  rw [ha, hb]
  calc
    _ ≤ _ := add_le_add (norm_add_le _ _) (norm_add_le _ _)
    _ = _ := by simp only [norm_mul, norm_conj]; ring

/-- On any two orientation-preserving planar differentials, the composite obeys the sharp
coefficient bound `|μ(G∘F)| ≤ (|μG|+|μF|)/(1+|μG| |μF|)`.

Hypotheses: both real determinants are strictly positive.

Sources: Derived here from the dilatation formula in Tu et al. (2021),
doi:10.1371/journal.pcbi.1009216, S2 Text, Eq. (S2) and Fig. A. -/
theorem norm_coefficient_comp_le {G F : ℂ →L[ℝ] ℂ} (hG : 0 < G.toLinearMap.det)
    (hF : 0 < F.toLinearMap.det) :
    ‖coefficient (G.comp F)‖ ≤ (‖coefficient G‖ + ‖coefficient F‖) /
      (1 + ‖coefficient G‖ * ‖coefficient F‖) := by
  obtain ⟨⟨_, hc⟩, h⟩ := dilatation_comp_le hG hF
  have hg := ((det_pos_iff G).1 hG).2
  have hf := ((det_pos_iff F).1 hF).2
  simp only [dilatation, div_mul_div_comm] at h
  have bound := (div_le_div_iff₀ (sub_pos.mpr hc) (mul_pos (sub_pos.mpr hg) (sub_pos.mpr hf))).1 h
  apply (le_div_iff₀ (by positivity)).2
  linarith only [bound]

/-- In the Cartesian partial derivatives `L(1), L(i)`, the coefficient is
`(L(1)+i L(i))/(L(1)-i L(i))`, using the same total-division convention on both sides.

Sources: Tu et al. (2021), doi:10.1371/journal.pcbi.1009216, Eq. (5). -/
theorem coefficient_eq_partials (L : ℂ →L[ℝ] ℂ) :
    coefficient L = (L 1 + I * L I) / (L 1 - I * L I) :=
  div_div_div_cancel_right₀ (by norm_num : (2 : ℂ) ≠ 0) _ _

end Complex.Beltrami
