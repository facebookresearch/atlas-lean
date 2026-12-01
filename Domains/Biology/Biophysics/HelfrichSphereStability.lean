/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The sphere condition and the zero mode of the Helfrich sphere

At radius $R > 0$, substituting $H = -1/R$, $K = 1/R^2$ and $\nabla^2 H = 0$
into the Helfrich shape equation gives the sphere condition
$pR^2 + 2\lambda R - k_c c_0(2-c_0 R) = 0$.

For bending modulus $k_c > 0$, radius $R > 0$, spontaneous curvature $c_0 \in \mathbb{R}$
and pressure difference $p \in \mathbb{R}$, the $l = 0$ coefficient in the spherical
second-variation formula is $q_0(p) = R(p + 2k_c c_0/R^2)$. It is nonnegative exactly
when $p \ge p_c - 12k_c/R^3$, where $p_c = 2k_c(6-c_0 R)/R^3$. The algebra uses only
$R > 0$; the statement retains $k_c > 0$ from the vesicle model.

The lower bound for the zero mode is separate from the upper bound $p \le p_c$ for
simultaneous nonnegativity of all modes $l \ge 2$. The upper bound alone therefore does
not cover arbitrary coefficients $a_{lm}$: linearized volume preservation excludes $a_{00}$.
This module evaluates the printed shape equation and mode formula; it does not derive the
variations or prove vesicle stability.

## References

* Z. C. Tu and Z. C. Ou-Yang, *Elastic Theory of Low-Dimensional Continua and Its Applications in
  Bio- and Nano-Structures*, Journal of Computational and Theoretical Nanoscience 5 (2008),
  no. 4, pp. 422–448, §III.B.1, Eqs. (77)–(78) (shape equation and sphere condition), and
  §III.B.2, p. 431 (spherical mode formula immediately before Eq. (83), the critical pressure).
* Ou-Yang Zhong-can and W. Helfrich, *Instability and Deformation of a Spherical Vesicle by
  Pressure*, Physical Review Letters 59 (1987), no. 21, pp. 2486–2488 (shape equation and
  original critical-pressure result).
* Ou-Yang Zhong-can and W. Helfrich, *Bending energy of vesicle membranes: General expressions
  for the first, second, and third variation of the shape energy and applications to spheres and
  cylinders*, Physical Review A 39 (1989), no. 10, pp. 5280–5288 (derivation of the shape equation).
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.HelfrichSphereStabilityWanted

/-- The left-hand side of the **Helfrich shape equation**
`p - 2λH + k_c (2H + c₀)(2H² - c₀ H - 2K) + 2 k_c ∇²H` at a point with mean curvature `H`,
Gaussian curvature `K` and `∇²H = lapH`. -/
def shapeLHS (p lam kc c₀ H K lapH : ℝ) : ℝ :=
  p - 2 * lam * H + kc * (2 * H + c₀) * (2 * H ^ 2 - c₀ * H - 2 * K) + 2 * kc * lapH

/-- **Shape equation at `K = H²` and `∇²H = 0`.** When the Gaussian curvature is the square
of the mean curvature and the mean-curvature Laplacian vanishes, the bending term reduces
to `-k_c c₀ H (2H + c₀)`. -/
theorem shapeLHS_at_mean_sq (p lam kc c₀ H : ℝ) :
    shapeLHS p lam kc c₀ H (H ^ 2) 0 = p - 2 * lam * H - kc * c₀ * H * (2 * H + c₀) := by
  unfold shapeLHS
  ring

/-- **Spherical substitution in the shape equation.** At radius `R > 0`, multiplying the
left-hand side at `H = -1/R`, `K = 1/R²` and `∇²H = 0` by `R²` gives the sphere polynomial. -/
theorem sq_mul_shapeLHS_sphere (p lam kc c₀ R : ℝ) (hR : 0 < R) :
    R ^ 2 * shapeLHS p lam kc c₀ (-1 / R) (1 / R ^ 2) 0 =
      p * R ^ 2 + 2 * lam * R - kc * c₀ * (2 - c₀ * R) := by
  have hK : (1 / R ^ 2 : ℝ) = (-1 / R) ^ 2 := by simp [div_pow]
  rw [hK, shapeLHS_at_mean_sq]
  field_simp [hR.ne']
  ring

/-- **The sphere condition** (Ou-Yang and Helfrich 1987; Tu and Ou-Yang 2008): for `R > 0`, the
round sphere of radius `R` (`H = -1/R`, `K = 1/R²`, `∇²H = 0`) satisfies the shape equation iff
`p R² + 2λR - k_c c₀ (2 - c₀ R) = 0`.

Source: Tu and Ou-Yang (2008), sphere condition; Ou-Yang and Helfrich (1987). -/
theorem shapeLHS_sphere_eq_zero_iff (p lam kc c₀ R : ℝ) (hR : 0 < R) :
    shapeLHS p lam kc c₀ (-1 / R) (1 / R ^ 2) 0 = 0 ↔
      p * R ^ 2 + 2 * lam * R - kc * c₀ * (2 - c₀ * R) = 0 := by
  rw [← sq_mul_shapeLHS_sphere p lam kc c₀ R hR, mul_eq_zero]
  simp [pow_ne_zero 2 hR.ne']

/-- The **mode coefficient** `q_l(p) = (R/2)[l(l+1) - 2]{2k_c [l(l+1) - c₀R]/R³ - p}` of the second
variation on the sphere of radius `R`. -/
noncomputable def modeCoeff (kc c₀ R p : ℝ) (l : ℕ) : ℝ :=
  R / 2 * ((l * (l + 1) : ℝ) - 2) * (2 * kc * ((l * (l + 1) : ℝ) - c₀ * R) / R ^ 3 - p)

/-- The **critical pressure** `p_c = 2k_c(6 - c₀R)/R³`. -/
noncomputable def criticalPressure (kc c₀ R : ℝ) : ℝ :=
  2 * kc * (6 - c₀ * R) / R ^ 3

/-- **The `l = 0` mode** (Tu and Ou-Yang 2008, clarified): for `k_c > 0` and `R > 0`,
`q_0(p) = R(p + 2k_c c₀/R²)`, and `q_0(p) ≥ 0` iff `p ≥ p_c - 12k_c/R³`.

Source: Tu and Ou-Yang (2008), second variation on the sphere. -/
theorem modeCoeff_zero (kc c₀ R p : ℝ) (hkc : 0 < kc) (hR : 0 < R) :
    modeCoeff kc c₀ R p 0 = R * (p + 2 * kc * c₀ / R ^ 2) ∧
      (0 ≤ modeCoeff kc c₀ R p 0 ↔ criticalPressure kc c₀ R - 12 * kc / R ^ 3 ≤ p) := by
  -- Keep the vesicle model's positive bending modulus; the algebra needs only `hR`.
  have _ := hkc
  have hmode : modeCoeff kc c₀ R p 0 = R * (p + 2 * kc * c₀ / R ^ 2) := by
    simp only [modeCoeff, Nat.cast_zero, zero_mul, zero_sub]
    field_simp [hR.ne']
    ring
  have hthreshold : criticalPressure kc c₀ R - 12 * kc / R ^ 3 = -(2 * kc * c₀ / R ^ 2) := by
    unfold criticalPressure
    field_simp [hR.ne']
    ring
  refine ⟨hmode, ?_⟩
  rw [hmode, hthreshold, mul_nonneg_iff_of_pos_left hR, neg_le_iff_add_nonneg]

end WantedExt.Biology.Biophysics.HelfrichSphereStabilityWanted
