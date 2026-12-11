/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.LaplaceTransform.PositiveDensity
public import Mathlib.LinearAlgebra.Matrix.Block

/-! # Characteristic rates and age profiles in a unidirectional division cascade

The newborn boundary equation is lower bidiagonal. Its characteristic values are precisely the
individual Euler–Lotka roots: migration to the next layer affects their eigenvectors, but does
not change the characteristic values. Ages are real and only their nonnegative ray is used.
Layer indices in `Fin J` start at zero.
-/

@[expose] public section

namespace Biology.LayeredAge

open MeasureTheory Real Set Filter
open scoped Topology

/-- For a real division rate `b`, its division-age density at `a ≥ 0` is the hazard times
survival, `b(a) exp(-∫₀ᵃ b)`. The same formula extends it to negative arguments, which are
never integrated in a layer transform.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, §2.2, Definition 3. -/
noncomputable def divisionDensity (b : ℝ → ℝ) (a : ℝ) : ℝ :=
  b a * exp (-(∫ u in 0..a, b u))

/-- For a real division rate `b` and real frequency `r`, the layer transform is the integral
of `exp(-r a) b(a) exp(-∫₀ᵃ b)` over positive ages, with value zero if not integrable.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, §2.2, Hypothesis/Definition 4. -/
noncomputable def layerTransform (b : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ a in Ioi (0 : ℝ), exp (-r * a) * divisionDensity b a

/-- For a positive constant division rate `d` and a positive staying probability `p`, the
intrinsic rate `(2p-1)d` solves the Euler–Lotka equation `2p F(r) = 1`. The calculation
also applies to any positive `p`, not only probabilities at most one.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, §2.2 and equation (8). -/
theorem eulerLotka_const {d p : ℝ} (hd : 0 < d) (hp : 0 < p) :
    2 * p * layerTransform (fun _ => d) ((2 * p - 1) * d) = 1 := by
  have h : ∀ a : ℝ, exp (-((2 * p - 1) * d) * a) * divisionDensity (fun _ => d) a =
      d * exp (-(2 * p * d) * a) := by
    intro a
    simp only [divisionDensity, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [mul_left_comm, ← exp_add]
    congr 2
    ring
  simp only [layerTransform, h, integral_const_mul, integral_exp_mul_Ioi (by positivity :
    -(2 * p * d) < 0), mul_zero, exp_zero]
  field_simp
  <;> ring

/-- With a positive hazard on positive ages and positive staying probability `p`, any two real
solutions of the layer's Euler–Lotka equation `2p F(r) = 1` are equal.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, §2.2, Hypothesis/Definition 4, Remark 5. -/
theorem intrinsicRate_unique {b : ℝ → ℝ} {p r s : ℝ} (hb : ∀ a > 0, 0 < b a) (hp : 0 < p)
    (hr : 2 * p * layerTransform b r = 1) (hs : 2 * p * layerTransform b s = 1) : r = s := by
  have h : 0 < 2 * p := by positivity
  apply eq_of_laplaceIntegral_eq_of_ne_zero (f := divisionDensity b)
    (fun a ha => mul_pos (hb a ha) (exp_pos _)) (q := 1 / (2 * p)) (by positivity)
  · apply (eq_div_iff h.ne').2
    simpa [layerTransform, mul_comm] using hr
  · apply (eq_div_iff h.ne').2
    simpa [layerTransform, mul_comm] using hs

/-- For any finite number `J` of consecutive layers, rates `b`, staying probabilities `p` and
real `r`, the newborn boundary matrix has diagonal `1 - 2 pⱼ Fⱼ(r)`, entry
`-2(1-pₖ) Fₖ(r)` immediately below column `k`, and zero elsewhere. Thus its null vectors
solve the newborn renewal balances, with no inflow into the first layer.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, §3.1, equation (11). -/
noncomputable def newbornMatrix {J : ℕ} (b : Fin J → ℝ → ℝ) (p : Fin J → ℝ) (r : ℝ) :
    Matrix (Fin J) (Fin J) ℝ := Matrix.of fun j k =>
  if j = k then 1 - 2 * p j * layerTransform (b j) r
  else if j.val = k.val + 1 then -(2 * (1 - p k) * layerTransform (b k) r) else 0

/-- With finitely many layers, positive hazards at positive ages and positive staying
probabilities, suppose each layer has a real Euler–Lotka root `λⱼ` (`2 pⱼ Fⱼ(λⱼ) = 1`).
At every real frequency `r` the newborn matrix is singular exactly when `r` is one of these
roots. No distinctness is needed. For zero layers neither side holds.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, §3.1, proof of Theorem 11, equation (11). -/
theorem det_newbornMatrix_eq_zero_iff {J : ℕ} {b : Fin J → ℝ → ℝ} {p l : Fin J → ℝ}
    (hb : ∀ j a, 0 < a → 0 < b j a) (hp : ∀ j, 0 < p j)
    (hl : ∀ j, 2 * p j * layerTransform (b j) (l j) = 1) (r : ℝ) :
    (newbornMatrix b p r).det = 0 ↔ r ∈ range l := by
  have htri : (newbornMatrix b p r).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hval : i.val < j.val := hij
    simp [newbornMatrix, ne_of_lt hij, show i.val ≠ j.val + 1 by omega]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  simp only [newbornMatrix, Matrix.of_apply, if_true, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, mem_range]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, intrinsicRate_unique (hb i) (hp i) (hl i) (by linarith)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, sub_eq_zero.mpr (hl i).symm⟩

/-- With positive layer hazards at positive ages and positive staying probabilities, let `λⱼ`
solve each Euler–Lotka equation and let layer `c` attain their maximum. Then `λ꜀` is the
greatest real frequency at which the coupled newborn matrix is singular, even in a tie.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, Hypothesis/Definition 7 and §3.1,
Theorem 11 (characteristic-value argument). -/
theorem leading_isGreatest {J : ℕ} {b : Fin J → ℝ → ℝ} {p l : Fin J → ℝ} (c : Fin J)
    (hb : ∀ j a, 0 < a → 0 < b j a) (hp : ∀ j, 0 < p j)
    (hl : ∀ j, 2 * p j * layerTransform (b j) (l j) = 1) (hc : ∀ j, l j ≤ l c) :
    IsGreatest {r | (newbornMatrix b p r).det = 0} (l c) := by
  refine ⟨(det_newbornMatrix_eq_zero_iff hb hp hl _).2 ⟨c, rfl⟩, ?_⟩
  intro r hr
  obtain ⟨j, rfl⟩ := (det_newbornMatrix_eq_zero_iff hb hp hl r).1 hr
  exact hc j

/-- With hazard `b`, real rate `r` and newborn density `v`, the separated age profile is
`v exp(-r a - ∫₀ᵃ b)`. Only nonnegative ages have biological meaning.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, §3.1, equation (10). -/
noncomputable def ageProfile (b : ℝ → ℝ) (r v a : ℝ) : ℝ :=
  v * exp (-r * a - ∫ u in 0..a, b u)

/-- For continuous real `b` and any rate `r` and newborn density `v`, the age profile takes
value `v` at birth and solves `N' = -(r+b)N` at each age. The hazard may be any continuous
extension to the real line of its values at nonnegative ages.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, equations (3) and (10). -/
theorem ageProfile_solves {b : ℝ → ℝ} (hb : Continuous b) (r v : ℝ) :
    ageProfile b r v 0 = v ∧ ∀ a, HasDerivAt (ageProfile b r v)
      (-(r + b a) * ageProfile b r v a) a := by
  refine ⟨by simp [ageProfile], fun a => ?_⟩
  have h := (((hasDerivAt_const_mul (-r) (x := a)).sub
    (hb.integral_hasStrictDerivAt 0 a).hasDerivAt).exp).const_mul v
  convert h using 1 <;> simp only [ageProfile] <;> ring

/-- For any real hazard `b`, frequency `r` and newborn amplitude `v`, the integrated division
flux of the separated profile is `v F(r)`. Both integrals use the zero convention outside
the Bochner convergence domain.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, §3.1, equations (10)–(11). -/
theorem integral_division_ageProfile (b : ℝ → ℝ) (r v : ℝ) :
    ∫ a in Ioi (0 : ℝ), b a * ageProfile b r v a = v * layerTransform b r := by
  rw [layerTransform, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
  simp only [ageProfile, divisionDensity, sub_eq_add_neg, exp_add]
  ring

end Biology.LayeredAge
