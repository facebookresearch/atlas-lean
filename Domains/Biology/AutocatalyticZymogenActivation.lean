/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.MichaelisMenten
public import Mathlib.Analysis.Real.Sqrt
import MathlibExt.Analysis.ODE.PolyhedralInvariant
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Quasi-steady-state error in autocatalytic zymogen activation

For intermolecular autocatalytic zymogen activation `Z + E ⇌ C → 2E`, the complex
equation in the conservation coordinates `(w, c)` factors over the two branches of the
`c`-nullcline. This file defines the reduced-solution predicate `IsReducedSolution`, the
lower nullcline branch `lowerNullcline` (the quasi-steady-state manifold), the nullcline
separation bound `phi`, the complex bound `lambdaZ`, the physical region `physicalRegion`
and its subregion `refinedRegion`, and the singular perturbation parameter
`singularPerturbationParameter`, and proves `qss_error_sq_le`: every solution starting in
`Λ*` satisfies `(c(t) - h⁻(w(t)))² ≤ (c(0) - h⁻(w(0)))² exp(-k₁ φ t) + ε² λ_Z²` for `t ≥ 0`.

Source: J. Eilertsen, M. A. Tyczynska and S. Schnell, "Hunting ε: The Origin and Validity of
Quasi-Steady-State Reductions in Enzyme Kinetics", SIAM Journal on Applied Dynamical Systems
20 (2021), 2450–2481, https://doi.org/10.1137/20m135073x;
preprint arXiv:2109.03957 (2021), https://doi.org/10.48550/arXiv.2109.03957.
-/

@[expose] public section

namespace WantedExt.Biology.AutocatalyticZymogenActivationWanted

open MathlibExt.Biology.Dynamics.MichaelisMenten

/-- A solution $(w, c)$ on $[0, \infty)$ of the mass-action system of intermolecular
autocatalytic zymogen activation $Z + E \rightleftharpoons C \to 2E$, with rate constants $k_1$,
$k_{-1}$ and $k_2$ in this order, in the conservation coordinates $w$ (zymogen converted) and
$c$ (complex): $w' = k_2 c$ and $c' = k_1 (e_0 + w - c)(z_0 - w - c) - (k_{-1} + k_2) c$.
The free concentrations are $z = z_0 - w - c$ and $e = e_0 + w - c$, so $z + c + w = z_0$ and
$z + e + 2c = z_0 + e_0$. The constants $z_0$ and $e_0$ fix the conservation class, and the
initial point $(w(0), c(0))$ may be any point. Eilertsen, Tyczynska and Schnell (2021),
eqs. (10a)–(10b), take positive rate constants, $z_0, e_0 \ge 0$ and $w(0) = c(0) = 0$.

Source: J. Eilertsen, M. A. Tyczynska and S. Schnell, "Hunting ε: The Origin and Validity of
Quasi-Steady-State Reductions in Enzyme Kinetics", SIAM Journal on Applied Dynamical Systems
20 (2021), 2450–2481, https://doi.org/10.1137/20m135073x; equation numbers of the preprint
arXiv:2109.03957v2. -/
def IsReducedSolution (k₁ kb k₂ z₀ e₀ : ℝ) (w c : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    HasDerivWithinAt w (k₂ * c t) (Set.Ici 0) t ∧
      HasDerivWithinAt c
        (complexRate k₁ kb k₂ (z₀ - w t - c t) (c t) (e₀ + w t - c t)) (Set.Ici 0) t

/-- The lower branch
$h^-(w) = \tfrac12\big(K_M + E_T - \sqrt{(K_M + E_T)^2 - 4 (e_0 + w)(z_0 - w)}\big)$ of the
$c$-nullcline of the zymogen activation system, the quasi-steady-state manifold, where $K_M$ is a
parameter, in the paper the Michaelis constant $(k_{-1} + k_2)/k_1$, and $E_T = z_0 + e_0$. The
square root of a negative number is taken to be $0$. Eilertsen, Tyczynska and Schnell (2021), eq.
(11a), define $h^-$ for positive rate constants and $z_0, e_0 \ge 0$.

Source: J. Eilertsen, M. A. Tyczynska and S. Schnell, "Hunting ε: The Origin and Validity of
Quasi-Steady-State Reductions in Enzyme Kinetics", SIAM Journal on Applied Dynamical Systems
20 (2021), 2450–2481, https://doi.org/10.1137/20m135073x; equation numbers of the preprint
arXiv:2109.03957v2. -/
noncomputable def lowerNullcline (KM z₀ e₀ w : ℝ) : ℝ :=
  (KM + (z₀ + e₀) -
    Real.sqrt ((KM + (z₀ + e₀)) ^ 2 - 4 * (e₀ + w) * (z₀ - w))) / 2

/-- The nullcline separation bound $\varphi = \sqrt{K_M (K_M + 2 E_T)}$ if $e_0 \le z_0$ and
$\varphi = \sqrt{(K_M + E_T)^2 - 4 e_0 z_0}$ if $z_0 < e_0$, where $K_M$ is a parameter, in the
paper the Michaelis constant $(k_{-1} + k_2)/k_1$, and $E_T = z_0 + e_0$. The square root of a
negative number is taken to be $0$. Eilertsen, Tyczynska and Schnell (2021), eq. (50), define
$\varphi$ for positive rate constants and $z_0, e_0 \ge 0$.

Source: J. Eilertsen, M. A. Tyczynska and S. Schnell, "Hunting ε: The Origin and Validity of
Quasi-Steady-State Reductions in Enzyme Kinetics", SIAM Journal on Applied Dynamical Systems
20 (2021), 2450–2481, https://doi.org/10.1137/20m135073x; equation numbers of the preprint
arXiv:2109.03957v2. -/
noncomputable def phi (KM z₀ e₀ : ℝ) : ℝ :=
  if e₀ ≤ z₀ then Real.sqrt (KM * (KM + 2 * (z₀ + e₀)))
  else Real.sqrt ((KM + (z₀ + e₀)) ^ 2 - 4 * e₀ * z₀)

/-- The quasi-steady-state complex bound
$\lambda_Z = \tfrac12\big(K_M + E_T - \sqrt{K_M (K_M + 2 E_T)}\big)$ if $e_0 < z_0$ and
$\lambda_Z = \tfrac12\big(K_M + E_T - \sqrt{(K_M + E_T)^2 - 4 e_0 z_0}\big)$ if $z_0 \le e_0$, where
$K_M$ is a parameter, in the paper the Michaelis constant $(k_{-1} + k_2)/k_1$, and
$E_T = z_0 + e_0$. The square root of a negative number is taken to be $0$. Eilertsen, Tyczynska and
Schnell (2021), Section 4, define $\lambda_Z$ for positive rate constants and $z_0, e_0 \ge 0$. For
$K_M > 0$ and $z_0, e_0 \ge 0$ they show that it is the maximum of the lower nullcline $h^-(w)$ over
$0 \le w \le z_0$ (Section 2.2); this definition does not prove that.

Source: J. Eilertsen, M. A. Tyczynska and S. Schnell, "Hunting ε: The Origin and Validity of
Quasi-Steady-State Reductions in Enzyme Kinetics", SIAM Journal on Applied Dynamical Systems
20 (2021), 2450–2481, https://doi.org/10.1137/20m135073x; equation numbers of the preprint
arXiv:2109.03957v2. -/
noncomputable def lambdaZ (KM z₀ e₀ : ℝ) : ℝ :=
  if e₀ < z₀ then
    (KM + (z₀ + e₀) - Real.sqrt (KM * (KM + 2 * (z₀ + e₀)))) / 2
  else
    (KM + (z₀ + e₀) - Real.sqrt ((KM + (z₀ + e₀)) ^ 2 - 4 * e₀ * z₀)) / 2

/-- The physical region
$\Lambda = \{(w, c) : w \ge 0,\ c \ge 0,\ c \le (z_0 + e_0)/2,\ c \le e_0 + w,\ c \le z_0 - w\}$
of the $(w, c)$ plane, where the free concentrations $z = z_0 - w - c$ and $e = e_0 + w - c$
are nonnegative. Eilertsen, Tyczynska and Schnell (2021), eq. (13), define it for
$z_0, e_0 \ge 0$.

Source: J. Eilertsen, M. A. Tyczynska and S. Schnell, "Hunting ε: The Origin and Validity of
Quasi-Steady-State Reductions in Enzyme Kinetics", SIAM Journal on Applied Dynamical Systems
20 (2021), 2450–2481, https://doi.org/10.1137/20m135073x; equation numbers of the preprint
arXiv:2109.03957v2. -/
def physicalRegion (z₀ e₀ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ (z₀ + e₀) / 2 ∧
    p.2 ≤ e₀ + p.1 ∧ p.2 ≤ z₀ - p.1}

/-- The subregion $\Lambda^* = \Lambda \cap \{(w, c) : c \le \lambda_Z\}$ of the physical region
$\Lambda$. Eilertsen, Tyczynska and Schnell (2021), eq. (14), define it for positive rate
constants and $z_0, e_0 \ge 0$, and show that it is positively invariant under the zymogen
activation flow; this definition does not prove that.

Source: J. Eilertsen, M. A. Tyczynska and S. Schnell, "Hunting ε: The Origin and Validity of
Quasi-Steady-State Reductions in Enzyme Kinetics", SIAM Journal on Applied Dynamical Systems
20 (2021), 2450–2481, https://doi.org/10.1137/20m135073x; equation numbers of the preprint
arXiv:2109.03957v2. -/
noncomputable def refinedRegion (KM z₀ e₀ : ℝ) : Set (ℝ × ℝ) :=
  physicalRegion z₀ e₀ ∩ {p | p.2 ≤ lambdaZ KM z₀ e₀}

/-- The dimensionless parameter
$\varepsilon = \frac{E_T}{K_M + E_T} \cdot \frac{k_2 / k_1}{\varphi}$, where $E_T = z_0 + e_0$,
$K_M = (k_{-1} + k_2)/k_1$ is the Michaelis constant and $\varphi$ is the nullcline separation
bound; a quotient by $0$ is taken to be $0$. Eilertsen, Tyczynska and Schnell (2021), eq. (55),
define it for positive rate constants and $z_0, e_0 \ge 0$.

Source: J. Eilertsen, M. A. Tyczynska and S. Schnell, "Hunting ε: The Origin and Validity of
Quasi-Steady-State Reductions in Enzyme Kinetics", SIAM Journal on Applied Dynamical Systems
20 (2021), 2450–2481, https://doi.org/10.1137/20m135073x; equation numbers of the preprint
arXiv:2109.03957v2. -/
noncomputable def singularPerturbationParameter (k₁ kb k₂ z₀ e₀ : ℝ) : ℝ :=
  let KM := michaelisConstant k₁ kb k₂
  (z₀ + e₀) / (KM + (z₀ + e₀)) * ((k₂ / k₁) / phi KM z₀ e₀)

/-- The Michaelis constant is positive for positive rate constants. -/
private theorem michaelisConstant_pos {k₁ kb k₂ : ℝ} (hk₁ : 0 < k₁) (hkb : 0 < kb)
    (hk₂ : 0 < k₂) : 0 < michaelisConstant k₁ kb k₂ := by
  unfold michaelisConstant
  exact div_pos (add_pos hkb hk₂) hk₁

/-- The discriminant under the square root in the nullcline branches. -/
private noncomputable def disc (KM z₀ e₀ w : ℝ) : ℝ :=
  (KM + (z₀ + e₀)) ^ 2 - 4 * (e₀ + w) * (z₀ - w)

/-- The discriminant is a sum of a positive term and a square. -/
private theorem disc_eq (KM z₀ e₀ w : ℝ) :
    disc KM z₀ e₀ w = KM * (KM + 2 * (z₀ + e₀)) + (z₀ - e₀ - 2 * w) ^ 2 := by
  unfold disc
  ring

/-- The discriminant is bounded below by the first-branch `φ²`. -/
private theorem disc_lower_bound {KM z₀ e₀ w : ℝ} :
    KM * (KM + 2 * (z₀ + e₀)) ≤ disc KM z₀ e₀ w := by
  rw [disc_eq]
  linarith [sq_nonneg (z₀ - e₀ - 2 * w)]

/-- The discriminant is strictly positive for `K_M > 0` and `E_T ≥ 0`. -/
private theorem disc_pos {KM z₀ e₀ w : ℝ} (hKM : 0 < KM) (hET : 0 ≤ z₀ + e₀) :
    0 < disc KM z₀ e₀ w := by
  refine lt_of_lt_of_le ?_ disc_lower_bound
  exact mul_pos hKM (by linarith)

/-- The upper branch `h⁺(w) = ½(K_M + E_T + √D(w))` of the `c`-nullcline. -/
private noncomputable def upperNullcline (KM z₀ e₀ w : ℝ) : ℝ :=
  (KM + (z₀ + e₀) + Real.sqrt (disc KM z₀ e₀ w)) / 2

/-- The separation bound `φ` is nonnegative. -/
private theorem phi_nonneg (KM z₀ e₀ : ℝ) : 0 ≤ phi KM z₀ e₀ := by
  unfold phi
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact Real.sqrt_nonneg _

/-- The square of `φ`, by branch. -/
private theorem phi_sq {KM z₀ e₀ : ℝ} (hKM : 0 < KM) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    (phi KM z₀ e₀) ^ 2 =
      (if e₀ ≤ z₀ then KM * (KM + 2 * (z₀ + e₀))
      else (KM + (z₀ + e₀)) ^ 2 - 4 * e₀ * z₀) := by
  unfold phi
  split_ifs with h
  · rw [Real.sq_sqrt]
    exact mul_nonneg hKM.le (by linarith)
  · rw [Real.sq_sqrt]
    have hid : (KM + (z₀ + e₀)) ^ 2 - 4 * e₀ * z₀
        = KM ^ 2 + 2 * KM * (z₀ + e₀) + (z₀ - e₀) ^ 2 := by ring
    rw [hid]
    exact add_nonneg (add_nonneg (sq_nonneg KM)
      (mul_nonneg (by linarith) (by linarith))) (sq_nonneg _)

/-- The separation bound `φ` is strictly positive for `K_M > 0`. -/
private theorem phi_pos {KM z₀ e₀ : ℝ} (hKM : 0 < KM) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    0 < phi KM z₀ e₀ := by
  unfold phi
  split_ifs with h
  · exact Real.sqrt_pos.mpr (mul_pos hKM (by linarith))
  · apply Real.sqrt_pos.mpr
    have hid : (KM + (z₀ + e₀)) ^ 2 - 4 * e₀ * z₀
        = KM ^ 2 + 2 * KM * (z₀ + e₀) + (z₀ - e₀) ^ 2 := by ring
    rw [hid]
    have h1 : 0 < KM ^ 2 := by positivity
    have h2 : 0 ≤ 2 * KM * (z₀ + e₀) := mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ (z₀ - e₀) ^ 2 := sq_nonneg _
    linarith

/-- For `w ≥ 0`, `φ²` is below the discriminant. -/
private theorem phi_sq_le_disc {KM z₀ e₀ w : ℝ} (hKM : 0 < KM) (hz₀ : 0 ≤ z₀)
    (he₀ : 0 ≤ e₀) (hw0 : 0 ≤ w) :
    (phi KM z₀ e₀) ^ 2 ≤ disc KM z₀ e₀ w := by
  rw [phi_sq hKM hz₀ he₀]
  split_ifs with hle
  · exact disc_lower_bound
  · unfold disc
    have h1 : 0 ≤ w * (w + e₀ - z₀) := mul_nonneg hw0 (by linarith)
    nlinarith [h1]

/-- `λ_Z` is `(K_M + E_T - φ) / 2`; the two `if` conditions agree up to the value at `e₀ = z₀`. -/
private theorem lambdaZ_eq (KM z₀ e₀ : ℝ) :
    lambdaZ KM z₀ e₀ = (KM + (z₀ + e₀) - phi KM z₀ e₀) / 2 := by
  unfold phi lambdaZ
  by_cases hL : e₀ < z₀
  · by_cases hP : e₀ ≤ z₀
    · simp only [hL, hP, ite_true]
    · exact absurd (le_of_lt hL) hP
  · by_cases hP : e₀ ≤ z₀
    · simp only [hL, hP, ite_false, ite_true]
      have heq : e₀ = z₀ := le_antisymm hP (not_lt.mp hL)
      subst heq
      have harg : (KM + (e₀ + e₀)) ^ 2 - 4 * e₀ * e₀
          = KM * (KM + 2 * (e₀ + e₀)) := by ring
      rw [harg]
    · simp only [hL, hP, ite_false]

/-- Comparison by squares against a nonnegative bound. -/
private theorem le_of_sq_le_sq {x y : ℝ} (hy : 0 ≤ y)
    (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  (le_abs_self x).trans (abs_le_of_sq_le_sq h hy)

/-- The complex bound `λ_Z` is nonnegative. -/
private theorem lambdaZ_nonneg {KM z₀ e₀ : ℝ} (hKM : 0 < KM) (hz₀ : 0 ≤ z₀)
    (he₀ : 0 ≤ e₀) : 0 ≤ lambdaZ KM z₀ e₀ := by
  rw [lambdaZ_eq]
  have hle : phi KM z₀ e₀ ≤ KM + (z₀ + e₀) := by
    refine le_of_sq_le_sq (by linarith) ?_
    rw [phi_sq hKM hz₀ he₀]
    split_ifs
    · nlinarith [sq_nonneg (z₀ + e₀)]
    · nlinarith [mul_nonneg hz₀ he₀]
  linarith

/-- For `w ≥ 0`, the lower nullcline is below `λ_Z`. -/
private theorem lower_le_lambdaZ {KM z₀ e₀ w : ℝ} (hKM : 0 < KM) (hz₀ : 0 ≤ z₀)
    (he₀ : 0 ≤ e₀) (hw0 : 0 ≤ w) :
    lowerNullcline KM z₀ e₀ w ≤ lambdaZ KM z₀ e₀ := by
  rw [lambdaZ_eq]
  unfold lowerNullcline
  have hDnn : 0 ≤ disc KM z₀ e₀ w := (disc_pos hKM (by linarith)).le
  have hle : phi KM z₀ e₀ ≤ Real.sqrt (disc KM z₀ e₀ w) := by
    refine le_of_sq_le_sq (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt hDnn]
    exact phi_sq_le_disc hKM hz₀ he₀ hw0
  unfold disc at hle
  linarith

/-- `λ_Z` is below the upper nullcline everywhere. -/
private theorem lambdaZ_le_upper (KM z₀ e₀ w : ℝ) :
    lambdaZ KM z₀ e₀ ≤ upperNullcline KM z₀ e₀ w := by
  rw [lambdaZ_eq]
  unfold upperNullcline
  linarith [phi_nonneg KM z₀ e₀, Real.sqrt_nonneg (disc KM z₀ e₀ w)]

/-- The complex rate factors over the two nullcline branches. -/
private theorem complexRate_eq_factor {k₁ kb k₂ KM z₀ e₀ w c : ℝ}
    (hKM : k₁ * KM = kb + k₂) (hD : 0 ≤ disc KM z₀ e₀ w) :
    complexRate k₁ kb k₂ (z₀ - w - c) c (e₀ + w - c) =
      k₁ * (c - lowerNullcline KM z₀ e₀ w) * (c - upperNullcline KM z₀ e₀ w) := by
  have hs2 : (Real.sqrt (disc KM z₀ e₀ w)) ^ 2 = disc KM z₀ e₀ w :=
    Real.sq_sqrt hD
  unfold disc at hs2
  unfold complexRate lowerNullcline upperNullcline disc at ⊢
  linear_combination c * hKM + (k₁ / 4) * hs2

/-- Derivative of the lower nullcline where the discriminant is positive. -/
private theorem hasDerivAt_lowerNullcline {KM z₀ e₀ w : ℝ}
    (hD : 0 < disc KM z₀ e₀ w) :
    HasDerivAt (fun w => lowerNullcline KM z₀ e₀ w)
      ((z₀ - e₀ - 2 * w) / Real.sqrt (disc KM z₀ e₀ w)) w := by
  have hlow : (fun w => lowerNullcline KM z₀ e₀ w)
      = fun w => (KM + (z₀ + e₀) -
        Real.sqrt ((KM + (z₀ + e₀)) ^ 2 - 4 * ((e₀ + w) * (z₀ - w)))) / 2 := by
    funext w
    unfold lowerNullcline
    congr 1
    congr 1
    congr 1
    ring
  have hdeq : disc KM z₀ e₀ w
      = (KM + (z₀ + e₀)) ^ 2 - 4 * ((e₀ + w) * (z₀ - w)) := by
    unfold disc
    ring
  rw [hlow]
  have h1 : HasDerivAt (fun w => e₀ + w) 1 w := (hasDerivAt_id' w).const_add e₀
  have h2 : HasDerivAt (fun w => z₀ - w) (-1) w :=
    ((hasDerivAt_const w z₀).sub (hasDerivAt_id' w)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun w => (e₀ + w) * (z₀ - w)) ((z₀ - w) - (e₀ + w)) w :=
    (h1.mul h2).congr_deriv (by ring)
  have h4 : HasDerivAt (fun w => 4 * ((e₀ + w) * (z₀ - w)))
      (4 * ((z₀ - w) - (e₀ + w))) w := h3.const_mul 4
  have hDpoly : HasDerivAt
      (fun w => (KM + (z₀ + e₀)) ^ 2 - 4 * ((e₀ + w) * (z₀ - w)))
      (-4 * (z₀ - e₀ - 2 * w)) w :=
    ((hasDerivAt_const w ((KM + (z₀ + e₀)) ^ 2)).sub h4).congr_deriv (by ring)
  have hD' : (KM + (z₀ + e₀)) ^ 2 - 4 * ((e₀ + w) * (z₀ - w)) ≠ 0 := by
    rw [← hdeq]
    exact ne_of_gt hD
  have hsqrt : HasDerivAt
      (fun w => Real.sqrt ((KM + (z₀ + e₀)) ^ 2 - 4 * ((e₀ + w) * (z₀ - w))))
      ((-4 * (z₀ - e₀ - 2 * w)) /
        (2 * Real.sqrt ((KM + (z₀ + e₀)) ^ 2 - 4 * ((e₀ + w) * (z₀ - w))))) w :=
    hDpoly.sqrt hD'
  have hfin : HasDerivAt
      (fun w => (KM + (z₀ + e₀) -
        Real.sqrt ((KM + (z₀ + e₀)) ^ 2 - 4 * ((e₀ + w) * (z₀ - w)))) / 2)
      ((0 - (-4 * (z₀ - e₀ - 2 * w)) /
        (2 * Real.sqrt ((KM + (z₀ + e₀)) ^ 2 - 4 * ((e₀ + w) * (z₀ - w))))) / 2) w :=
    ((hasDerivAt_const w (KM + (z₀ + e₀))).sub hsqrt).div_const 2
  refine hfin.congr_deriv ?_
  rw [hdeq]
  have hsqrt_ne : Real.sqrt ((KM + (z₀ + e₀)) ^ 2 - 4 * ((e₀ + w) * (z₀ - w))) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by rw [← hdeq]; exact hD)
  field_simp
  ring

/-- On `0 ≤ w ≤ z₀`, the nullcline slope is bounded by `E_T / (K_M + E_T)`. -/
private theorem derivNullcline_abs_le {KM z₀ e₀ w : ℝ} (hKM : 0 < KM) (hz₀ : 0 ≤ z₀)
    (he₀ : 0 ≤ e₀) (hw0 : 0 ≤ w) (hwz : w ≤ z₀) :
    |(z₀ - e₀ - 2 * w) / Real.sqrt (disc KM z₀ e₀ w)|
      ≤ (z₀ + e₀) / (KM + (z₀ + e₀)) := by
  have hDpos : 0 < disc KM z₀ e₀ w := disc_pos hKM (by linarith)
  have hDnn : 0 ≤ disc KM z₀ e₀ w := hDpos.le
  have hS : 0 < KM + (z₀ + e₀) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (disc KM z₀ e₀ w) := Real.sqrt_pos.mpr hDpos
  have hmul : |z₀ - e₀ - 2 * w| * (KM + (z₀ + e₀))
      ≤ (z₀ + e₀) * Real.sqrt (disc KM z₀ e₀ w) := by
    refine le_of_sq_le_sq (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) ?_
    rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hDnn]
    have hid : (z₀ + e₀) ^ 2 * disc KM z₀ e₀ w
          - (z₀ - e₀ - 2 * w) ^ 2 * (KM + (z₀ + e₀)) ^ 2
        = 4 * (e₀ + w) * (z₀ - w) * KM * (KM + 2 * (z₀ + e₀)) := by
      unfold disc
      ring
    have ha : 0 ≤ e₀ + w := by linarith
    have hb : 0 ≤ z₀ - w := by linarith
    have hnn : 0 ≤ 4 * (e₀ + w) * (z₀ - w) * KM * (KM + 2 * (z₀ + e₀)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hb) hKM.le)
        (by linarith)
    linarith
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ hsqrt_pos]
  exact calc |z₀ - e₀ - 2 * w|
      ≤ ((z₀ + e₀) * Real.sqrt (disc KM z₀ e₀ w)) / (KM + (z₀ + e₀)) :=
        (le_div_iff₀ hS).mpr hmul
    _ = (z₀ + e₀) / (KM + (z₀ + e₀)) * Real.sqrt (disc KM z₀ e₀ w) := by ring

/-- The zymogen vector field on `(w, c)`-space. -/
private def zymogenField (k₁ kb k₂ z₀ e₀ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (k₂ * x.2, complexRate k₁ kb k₂ (z₀ - x.1 - x.2) x.2 (e₀ + x.1 - x.2))

/-- The field is locally Lipschitz (it is polynomial). -/
private theorem zymogenField_lipschitz (k₁ kb k₂ z₀ e₀ : ℝ) :
    LocallyLipschitz (zymogenField k₁ kb k₂ z₀ e₀) := by
  have h1 : ContDiff ℝ 1 (fun x : ℝ × ℝ => k₂ * x.2) := by fun_prop
  have h2 : ContDiff ℝ 1
      (fun x : ℝ × ℝ =>
        complexRate k₁ kb k₂ (z₀ - x.1 - x.2) x.2 (e₀ + x.1 - x.2)) := by
    unfold complexRate
    fun_prop
  have hC : ContDiff ℝ 1 (zymogenField k₁ kb k₂ z₀ e₀) := by
    unfold zymogenField
    exact ContDiff.prodMk h1 h2
  exact hC.locallyLipschitz

/-- The six face functionals of `Λ*`: `-w`, `-c`, `c`, `c - w`, `w + c`, `c`. -/
private noncomputable def faceForm : Fin 6 → (ℝ × ℝ) →L[ℝ] ℝ :=
  ![-(ContinuousLinearMap.fst ℝ ℝ ℝ), -(ContinuousLinearMap.snd ℝ ℝ ℝ),
    ContinuousLinearMap.snd ℝ ℝ ℝ,
    ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ,
    ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ,
    ContinuousLinearMap.snd ℝ ℝ ℝ]

/-- The six face bounds of `Λ*`. -/
private noncomputable def faceBound (KM z₀ e₀ : ℝ) : Fin 6 → ℝ :=
  ![0, 0, (z₀ + e₀) / 2, e₀, z₀, lambdaZ KM z₀ e₀]

/-- Evaluation of the face functionals. -/
private theorem faceForm_eval (x : ℝ × ℝ) :
    faceForm 0 x = -(x.1) ∧ faceForm 1 x = -(x.2) ∧ faceForm 2 x = x.2 ∧
      faceForm 3 x = x.2 - x.1 ∧ faceForm 4 x = x.1 + x.2 ∧
      faceForm 5 x = x.2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Evaluation of the face bounds. -/
private theorem faceBound_eval (KM z₀ e₀ : ℝ) :
    faceBound KM z₀ e₀ 0 = 0 ∧ faceBound KM z₀ e₀ 1 = 0 ∧
      faceBound KM z₀ e₀ 2 = (z₀ + e₀) / 2 ∧ faceBound KM z₀ e₀ 3 = e₀ ∧
      faceBound KM z₀ e₀ 4 = z₀ ∧ faceBound KM z₀ e₀ 5 = lambdaZ KM z₀ e₀ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Λ*` is the polyhedron cut out by the six faces. -/
private theorem refinedRegion_eq_polyhedron (KM z₀ e₀ : ℝ) :
    refinedRegion KM z₀ e₀
      = MathlibExt.Analysis.ODE.polyhedron faceForm (faceBound KM z₀ e₀) := by
  ext x
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := faceForm_eval x
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := faceBound_eval KM z₀ e₀
  simp only [refinedRegion, physicalRegion, Set.mem_inter_iff, Set.mem_ofPred_eq,
    MathlibExt.Analysis.ODE.polyhedron]
  constructor
  · intro hx k
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hx
    fin_cases k
    · change faceForm 0 x ≤ faceBound KM z₀ e₀ 0
      rw [e0, b0]
      linarith
    · change faceForm 1 x ≤ faceBound KM z₀ e₀ 1
      rw [e1, b1]
      linarith
    · change faceForm 2 x ≤ faceBound KM z₀ e₀ 2
      rw [e2, b2]
      exact h3
    · change faceForm 3 x ≤ faceBound KM z₀ e₀ 3
      rw [e3, b3]
      linarith
    · change faceForm 4 x ≤ faceBound KM z₀ e₀ 4
      rw [e4, b4]
      linarith
    · change faceForm 5 x ≤ faceBound KM z₀ e₀ 5
      rw [e5, b5]
      exact h6
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    rw [e0, b0] at h0
    rw [e1, b1] at h1
    rw [e2, b2] at h2
    rw [e3, b3] at h3
    rw [e4, b4] at h4
    rw [e5, b5] at h5
    exact ⟨⟨by linarith, by linarith, h2, by linarith, by linarith⟩, h5⟩

/-- On each active face of `Λ*`, the field points inward. -/
private theorem face_hbd {k₁ kb k₂ KM z₀ e₀ : ℝ} (hk₁ : 0 < k₁) (hkb : 0 < kb)
    (hk₂ : 0 < k₂) (hKM : k₁ * KM = kb + k₂) (hKMpos : 0 < KM) (hz₀ : 0 ≤ z₀)
    (he₀ : 0 ≤ e₀) (x : ℝ × ℝ)
    (hx : x ∈ MathlibExt.Analysis.ODE.polyhedron faceForm (faceBound KM z₀ e₀))
    (k : Fin 6) (hk : faceForm k x = faceBound KM z₀ e₀ k) :
    faceForm k (zymogenField k₁ kb k₂ z₀ e₀ x) ≤ 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := faceForm_eval x
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := faceBound_eval KM z₀ e₀
  obtain ⟨f0, f1, f2, f3, f4, f5⟩ := faceForm_eval (zymogenField k₁ kb k₂ z₀ e₀ x)
  have hb0 : -x.1 ≤ 0 := by have h := hx 0; rw [e0, b0] at h; exact h
  have hb1 : -x.2 ≤ 0 := by have h := hx 1; rw [e1, b1] at h; exact h
  have hb2 : x.2 ≤ (z₀ + e₀) / 2 := by have h := hx 2; rw [e2, b2] at h; exact h
  have hb3 : x.2 - x.1 ≤ e₀ := by have h := hx 3; rw [e3, b3] at h; exact h
  have hb4 : x.1 + x.2 ≤ z₀ := by have h := hx 4; rw [e4, b4] at h; exact h
  have hb5 : x.2 ≤ lambdaZ KM z₀ e₀ := by have h := hx 5; rw [e5, b5] at h; exact h
  have hx2nn : 0 ≤ x.2 := by linarith
  have hkbk2 : 0 ≤ kb + k₂ := (add_pos hkb hk₂).le
  fin_cases k
  · change faceForm 0 (zymogenField k₁ kb k₂ z₀ e₀ x) ≤ 0
    rw [f0]
    change -(k₂ * x.2) ≤ 0
    have hnn : 0 ≤ k₂ * x.2 := mul_nonneg hk₂.le hx2nn
    linarith
  · change faceForm 1 (zymogenField k₁ kb k₂ z₀ e₀ x) ≤ 0
    rw [f1]
    change -(complexRate k₁ kb k₂ (z₀ - x.1 - x.2) x.2 (e₀ + x.1 - x.2)) ≤ 0
    have hxk : faceForm 1 x = faceBound KM z₀ e₀ 1 := hk
    rw [e1, b1] at hxk
    have hx2 : x.2 = 0 := by linarith
    rw [hx2]
    have he : 0 ≤ e₀ + x.1 - 0 := by linarith [hb3, hx2]
    have hz : 0 ≤ z₀ - x.1 - 0 := by linarith [hb4, hx2]
    have hnn : 0 ≤ complexRate k₁ kb k₂ (z₀ - x.1 - 0) 0 (e₀ + x.1 - 0) := by
      unfold complexRate
      have hprod : 0 ≤ k₁ * (e₀ + x.1 - 0) * (z₀ - x.1 - 0) :=
        mul_nonneg (mul_nonneg hk₁.le he) hz
      linarith
    linarith
  · change faceForm 2 (zymogenField k₁ kb k₂ z₀ e₀ x) ≤ 0
    rw [f2]
    change complexRate k₁ kb k₂ (z₀ - x.1 - x.2) x.2 (e₀ + x.1 - x.2) ≤ 0
    have hxk : faceForm 2 x = faceBound KM z₀ e₀ 2 := hk
    rw [e2, b2] at hxk
    have he : 0 ≤ e₀ + x.1 - x.2 := by linarith [hb3]
    have hz : 0 ≤ z₀ - x.1 - x.2 := by linarith [hb4]
    have he0 : e₀ + x.1 - x.2 = 0 := by linarith [hxk]
    have hz0 : z₀ - x.1 - x.2 = 0 := by linarith [hxk]
    have hcr : complexRate k₁ kb k₂ (z₀ - x.1 - x.2) x.2 (e₀ + x.1 - x.2)
        = k₁ * 0 * 0 - (kb + k₂) * x.2 := by
      unfold complexRate
      rw [he0, hz0]
    rw [hcr]
    have hx2b : 0 ≤ x.2 := by linarith [hxk, hz₀, he₀]
    have hnn : 0 ≤ (kb + k₂) * x.2 := mul_nonneg hkbk2 hx2b
    linarith
  · change faceForm 3 (zymogenField k₁ kb k₂ z₀ e₀ x) ≤ 0
    rw [f3]
    change (complexRate k₁ kb k₂ (z₀ - x.1 - x.2) x.2 (e₀ + x.1 - x.2))
        - (k₂ * x.2) ≤ 0
    have hxk : faceForm 3 x = faceBound KM z₀ e₀ 3 := hk
    rw [e3, b3] at hxk
    have he0 : e₀ + x.1 - x.2 = 0 := by linarith
    have hcr : complexRate k₁ kb k₂ (z₀ - x.1 - x.2) x.2 (e₀ + x.1 - x.2)
        = k₁ * 0 * (z₀ - x.1 - x.2) - (kb + k₂) * x.2 := by
      unfold complexRate
      rw [he0]
    rw [hcr]
    have hnn : 0 ≤ (kb + k₂) * x.2 + k₂ * x.2 := by
      have h1 := mul_nonneg hkbk2 hx2nn
      have h2 := mul_nonneg hk₂.le hx2nn
      linarith
    linarith
  · change faceForm 4 (zymogenField k₁ kb k₂ z₀ e₀ x) ≤ 0
    rw [f4]
    change (k₂ * x.2)
        + (complexRate k₁ kb k₂ (z₀ - x.1 - x.2) x.2 (e₀ + x.1 - x.2)) ≤ 0
    have hxk : faceForm 4 x = faceBound KM z₀ e₀ 4 := hk
    rw [e4, b4] at hxk
    have hz0 : z₀ - x.1 - x.2 = 0 := by linarith
    have hcr : complexRate k₁ kb k₂ (z₀ - x.1 - x.2) x.2 (e₀ + x.1 - x.2)
        = k₁ * (e₀ + x.1 - x.2) * 0 - (kb + k₂) * x.2 := by
      unfold complexRate
      rw [hz0]
    rw [hcr]
    have hnn : 0 ≤ kb * x.2 := mul_nonneg hkb.le hx2nn
    linarith
  · change faceForm 5 (zymogenField k₁ kb k₂ z₀ e₀ x) ≤ 0
    rw [f5]
    change complexRate k₁ kb k₂ (z₀ - x.1 - x.2) x.2 (e₀ + x.1 - x.2) ≤ 0
    have hxk : faceForm 5 x = faceBound KM z₀ e₀ 5 := hk
    rw [e5, b5] at hxk
    have hw0 : 0 ≤ x.1 := by linarith [hb0]
    have hDnn : 0 ≤ disc KM z₀ e₀ x.1 := (disc_pos hKMpos (by linarith)).le
    have hfact := complexRate_eq_factor (w := x.1) (c := x.2) hKM hDnn
    rw [hfact, hxk]
    have hlo := lower_le_lambdaZ hKMpos hz₀ he₀ hw0
    have hup := lambdaZ_le_upper KM z₀ e₀ x.1
    have hA : 0 ≤ lambdaZ KM z₀ e₀ - lowerNullcline KM z₀ e₀ x.1 :=
      sub_nonneg.mpr hlo
    have hB : lambdaZ KM z₀ e₀ - upperNullcline KM z₀ e₀ x.1 ≤ 0 :=
      sub_nonpos.mpr hup
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk₁.le hA) hB

/-- Solutions starting in `Λ*` stay in `Λ*`. -/
private theorem mem_refinedRegion {k₁ kb k₂ z₀ e₀ : ℝ} (w c : ℝ → ℝ)
    (hk₁ : 0 < k₁) (hkb : 0 < kb) (hk₂ : 0 < k₂) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀)
    (hsol : IsReducedSolution k₁ kb k₂ z₀ e₀ w c)
    (hinit : (w 0, c 0) ∈ refinedRegion (michaelisConstant k₁ kb k₂) z₀ e₀)
    {t : ℝ} (ht : 0 ≤ t) :
    (w t, c t) ∈ refinedRegion (michaelisConstant k₁ kb k₂) z₀ e₀ := by
  rw [refinedRegion_eq_polyhedron] at hinit ⊢
  have hKM : k₁ * michaelisConstant k₁ kb k₂ = kb + k₂ := by
    unfold michaelisConstant
    field_simp
  have hKMpos : 0 < michaelisConstant k₁ kb k₂ :=
    michaelisConstant_pos hk₁ hkb hk₂
  have hu : ∀ s ∈ Set.Icc 0 t,
      HasDerivWithinAt (fun s => (w s, c s))
        (zymogenField k₁ kb k₂ z₀ e₀ (w s, c s)) (Set.Icc 0 t) s := by
    intro s hs
    obtain ⟨hw, hc⟩ := hsol s hs.1
    have hsub : Set.Icc 0 t ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
    have hw' : HasDerivWithinAt w (k₂ * c s) (Set.Icc 0 t) s :=
      HasFDerivWithinAt.mono hw hsub
    have hc' : HasDerivWithinAt c
        (complexRate k₁ kb k₂ (z₀ - w s - c s) (c s) (e₀ + w s - c s))
        (Set.Icc 0 t) s := HasFDerivWithinAt.mono hc hsub
    exact hw'.prodMk hc'
  have hmem := MathlibExt.Analysis.ODE.mapsTo_polyhedron
    (zymogenField_lipschitz k₁ kb k₂ z₀ e₀)
    (face_hbd hk₁ hkb hk₂ hKM hKMpos hz₀ he₀) hu hinit
  exact hmem ⟨ht, le_rfl⟩

/-- The squared error and its derivative along a solution. -/
private theorem hasDerivWithinAt_errSq {k₁ kb k₂ KM z₀ e₀ : ℝ} {w c : ℝ → ℝ}
    (hw : ∀ t, 0 ≤ t → HasDerivWithinAt w (k₂ * c t) (Set.Ici 0) t)
    (hc : ∀ t, 0 ≤ t → HasDerivWithinAt c
      (complexRate k₁ kb k₂ (z₀ - w t - c t) (c t) (e₀ + w t - c t)) (Set.Ici 0) t)
    (hD : ∀ t, 0 ≤ t → 0 < disc KM z₀ e₀ (w t))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => (c t - lowerNullcline KM z₀ e₀ (w t)) ^ 2)
      (2 * (c t - lowerNullcline KM z₀ e₀ (w t)) *
        (complexRate k₁ kb k₂ (z₀ - w t - c t) (c t) (e₀ + w t - c t)
          - ((z₀ - e₀ - 2 * w t) / Real.sqrt (disc KM z₀ e₀ (w t))) * (k₂ * c t)))
      (Set.Ici 0) t := by
  have hnull := hasDerivAt_lowerNullcline (hD t ht)
  have hcomp : HasDerivWithinAt ((fun w => lowerNullcline KM z₀ e₀ w) ∘ w)
      (((z₀ - e₀ - 2 * w t) / Real.sqrt (disc KM z₀ e₀ (w t))) * (k₂ * c t))
      (Set.Ici 0) t :=
    HasDerivAt.comp_hasDerivWithinAt t hnull (hw t ht)
  have herr : HasDerivWithinAt (fun t => c t - lowerNullcline KM z₀ e₀ (w t))
      (complexRate k₁ kb k₂ (z₀ - w t - c t) (c t) (e₀ + w t - c t)
        - ((z₀ - e₀ - 2 * w t) / Real.sqrt (disc KM z₀ e₀ (w t))) * (k₂ * c t))
      (Set.Ici 0) t := (hc t ht).sub hcomp
  have hsq := herr.mul herr
  have hfun : ((fun t => c t - lowerNullcline KM z₀ e₀ (w t))
        * (fun t => c t - lowerNullcline KM z₀ e₀ (w t)))
        = fun t => (c t - lowerNullcline KM z₀ e₀ (w t)) ^ 2 := by
    funext t
    simp only [Pi.mul_apply]
    ring
  rw [hfun] at hsq
  refine hsq.congr_deriv ?_
  ring

/-- The differential inequality for the squared error on `Λ*`. -/
private theorem errSq_deriv_le {k₁ kb k₂ KM z₀ e₀ : ℝ} {w c : ℝ → ℝ} {t : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hKM : k₁ * KM = kb + k₂) (hKMpos : 0 < KM)
    (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀)
    (hw0 : 0 ≤ w t) (hwz : w t ≤ z₀) (hc0 : 0 ≤ c t)
    (hcL : c t ≤ lambdaZ KM z₀ e₀) :
    2 * (c t - lowerNullcline KM z₀ e₀ (w t)) *
        (complexRate k₁ kb k₂ (z₀ - w t - c t) (c t) (e₀ + w t - c t)
          - ((z₀ - e₀ - 2 * w t) / Real.sqrt (disc KM z₀ e₀ (w t))) * (k₂ * c t))
      ≤ -(k₁ * phi KM z₀ e₀) * (c t - lowerNullcline KM z₀ e₀ (w t)) ^ 2
        + (((z₀ + e₀) / (KM + (z₀ + e₀)) * k₂ * lambdaZ KM z₀ e₀) ^ 2
          / (k₁ * phi KM z₀ e₀)) := by
  have hDnn : 0 ≤ disc KM z₀ e₀ (w t) := (disc_pos hKMpos (by linarith)).le
  have hfact := complexRate_eq_factor (w := w t) (c := c t) hKM hDnn
  have hsqrt_ge : phi KM z₀ e₀ ≤ Real.sqrt (disc KM z₀ e₀ (w t)) := by
    refine le_of_sq_le_sq (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt hDnn]
    exact phi_sq_le_disc hKMpos hz₀ he₀ hw0
  have hlam := lambdaZ_eq KM z₀ e₀
  have hcon : c t - upperNullcline KM z₀ e₀ (w t) ≤ -(phi KM z₀ e₀) := by
    unfold upperNullcline
    linarith [hsqrt_ge, hcL, hlam]
  have hD1 : |(z₀ - e₀ - 2 * w t) / Real.sqrt (disc KM z₀ e₀ (w t))|
      ≤ (z₀ + e₀) / (KM + (z₀ + e₀)) :=
    derivNullcline_abs_le hKMpos hz₀ he₀ hw0 hwz
  have hlamnn : 0 ≤ lambdaZ KM z₀ e₀ := lambdaZ_nonneg hKMpos hz₀ he₀
  have hcabs : |c t| ≤ lambdaZ KM z₀ e₀ := abs_le.mpr ⟨by linarith, hcL⟩
  have hphi : 0 < phi KM z₀ e₀ := phi_pos hKMpos hz₀ he₀
  have hδ : 0 < k₁ * phi KM z₀ e₀ := mul_pos hk₁ hphi
  have hS : 0 < KM + (z₀ + e₀) := by linarith
  rw [hfact]
  have hMδ : (((z₀ + e₀) / (KM + (z₀ + e₀)) * k₂ * lambdaZ KM z₀ e₀) ^ 2
        / (k₁ * phi KM z₀ e₀)) * (k₁ * phi KM z₀ e₀)
      = ((z₀ + e₀) / (KM + (z₀ + e₀)) * k₂ * lambdaZ KM z₀ e₀) ^ 2 :=
    div_mul_cancel₀ _ (ne_of_gt hδ)
  rw [← mul_le_mul_iff_of_pos_right hδ]
  have hR : (-(k₁ * phi KM z₀ e₀)
        * (c t - lowerNullcline KM z₀ e₀ (w t)) ^ 2
        + ((z₀ + e₀) / (KM + (z₀ + e₀)) * k₂ * lambdaZ KM z₀ e₀) ^ 2
          / (k₁ * phi KM z₀ e₀)) * (k₁ * phi KM z₀ e₀)
      = -((k₁ * phi KM z₀ e₀) ^ 2 * (c t - lowerNullcline KM z₀ e₀ (w t)) ^ 2)
        + ((z₀ + e₀) / (KM + (z₀ + e₀)) * k₂ * lambdaZ KM z₀ e₀) ^ 2 := by
    rw [add_mul, hMδ]
    ring
  rw [hR]
  have hE2nn : 0 ≤ (c t - lowerNullcline KM z₀ e₀ (w t)) ^ 2 := sq_nonneg _
  have hT1 : 2 * k₁ * (c t - lowerNullcline KM z₀ e₀ (w t)) ^ 2
        * (c t - upperNullcline KM z₀ e₀ (w t) + phi KM z₀ e₀) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (by norm_num) hk₁.le) hE2nn) (by linarith [hcon])
  have hT1δ : (2 * k₁ * (c t - lowerNullcline KM z₀ e₀ (w t)) ^ 2
        * (c t - upperNullcline KM z₀ e₀ (w t) + phi KM z₀ e₀))
        * (k₁ * phi KM z₀ e₀) ≤ 0 * (k₁ * phi KM z₀ e₀) :=
    mul_le_mul_of_nonneg_right hT1 hδ.le
  have hYa : |(c t - lowerNullcline KM z₀ e₀ (w t))
        * ((z₀ - e₀ - 2 * w t) / Real.sqrt (disc KM z₀ e₀ (w t))) * k₂ * c t|
      ≤ |(c t - lowerNullcline KM z₀ e₀ (w t))|
        * ((z₀ + e₀) / (KM + (z₀ + e₀)) * k₂ * lambdaZ KM z₀ e₀) := by
    have e1 : |(c t - lowerNullcline KM z₀ e₀ (w t))
          * ((z₀ - e₀ - 2 * w t) / Real.sqrt (disc KM z₀ e₀ (w t))) * k₂ * c t|
        = |(c t - lowerNullcline KM z₀ e₀ (w t))|
          * |(z₀ - e₀ - 2 * w t) / Real.sqrt (disc KM z₀ e₀ (w t))|
          * k₂ * |c t| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hk₂]
    rw [e1]
    have hsig : 0 ≤ (z₀ + e₀) / (KM + (z₀ + e₀)) := div_nonneg (by linarith) hS.le
    have h2 : |(z₀ - e₀ - 2 * w t) / Real.sqrt (disc KM z₀ e₀ (w t))| * |c t|
        ≤ (z₀ + e₀) / (KM + (z₀ + e₀)) * lambdaZ KM z₀ e₀ :=
      mul_le_mul hD1 hcabs (abs_nonneg _) hsig
    calc |(c t - lowerNullcline KM z₀ e₀ (w t))|
          * |(z₀ - e₀ - 2 * w t) / Real.sqrt (disc KM z₀ e₀ (w t))| * k₂ * |c t|
          = (|(c t - lowerNullcline KM z₀ e₀ (w t))| * k₂)
            * (|(z₀ - e₀ - 2 * w t) / Real.sqrt (disc KM z₀ e₀ (w t))| * |c t|) := by
            ring
        _ ≤ (|(c t - lowerNullcline KM z₀ e₀ (w t))| * k₂)
            * ((z₀ + e₀) / (KM + (z₀ + e₀)) * lambdaZ KM z₀ e₀) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg _) hk₂.le)
        _ = |(c t - lowerNullcline KM z₀ e₀ (w t))|
            * ((z₀ + e₀) / (KM + (z₀ + e₀)) * k₂ * lambdaZ KM z₀ e₀) := by
            ring
  have hT2 : -(2 * ((c t - lowerNullcline KM z₀ e₀ (w t))
        * ((z₀ - e₀ - 2 * w t) / Real.sqrt (disc KM z₀ e₀ (w t))) * k₂ * c t))
      ≤ 2 * (|(c t - lowerNullcline KM z₀ e₀ (w t))|
        * ((z₀ + e₀) / (KM + (z₀ + e₀)) * k₂ * lambdaZ KM z₀ e₀)) := by
    have h1 : |(2 : ℝ) * ((c t - lowerNullcline KM z₀ e₀ (w t))
          * ((z₀ - e₀ - 2 * w t) / Real.sqrt (disc KM z₀ e₀ (w t))) * k₂ * c t)|
        = 2 * |(c t - lowerNullcline KM z₀ e₀ (w t))
          * ((z₀ - e₀ - 2 * w t) / Real.sqrt (disc KM z₀ e₀ (w t))) * k₂ * c t| := by
      rw [abs_mul]
      norm_num
    have h2 : -(2 * ((c t - lowerNullcline KM z₀ e₀ (w t))
          * ((z₀ - e₀ - 2 * w t) / Real.sqrt (disc KM z₀ e₀ (w t))) * k₂ * c t))
        ≤ |(2 : ℝ) * ((c t - lowerNullcline KM z₀ e₀ (w t))
          * ((z₀ - e₀ - 2 * w t) / Real.sqrt (disc KM z₀ e₀ (w t))) * k₂ * c t)| :=
      neg_le_abs _
    rw [h1] at h2
    have h3 : 2 * |(c t - lowerNullcline KM z₀ e₀ (w t))
          * ((z₀ - e₀ - 2 * w t) / Real.sqrt (disc KM z₀ e₀ (w t))) * k₂ * c t|
        ≤ 2 * (|(c t - lowerNullcline KM z₀ e₀ (w t))|
          * ((z₀ + e₀) / (KM + (z₀ + e₀)) * k₂ * lambdaZ KM z₀ e₀)) :=
      mul_le_mul_of_nonneg_left hYa (by norm_num)
    exact h2.trans h3
  have hT2δ : (-(2 * ((c t - lowerNullcline KM z₀ e₀ (w t))
        * ((z₀ - e₀ - 2 * w t) / Real.sqrt (disc KM z₀ e₀ (w t))) * k₂ * c t)))
        * (k₁ * phi KM z₀ e₀)
      ≤ (2 * (|(c t - lowerNullcline KM z₀ e₀ (w t))|
        * ((z₀ + e₀) / (KM + (z₀ + e₀)) * k₂ * lambdaZ KM z₀ e₀)))
        * (k₁ * phi KM z₀ e₀) :=
    mul_le_mul_of_nonneg_right hT2 hδ.le
  have hE2 : |(c t - lowerNullcline KM z₀ e₀ (w t))| ^ 2
      = (c t - lowerNullcline KM z₀ e₀ (w t)) ^ 2 := sq_abs _
  have hsq : 0 ≤ ((k₁ * phi KM z₀ e₀)
        * |(c t - lowerNullcline KM z₀ e₀ (w t))|
        - (z₀ + e₀) / (KM + (z₀ + e₀)) * k₂ * lambdaZ KM z₀ e₀) ^ 2 :=
    sq_nonneg _
  have hYmul : (2 * |(c t - lowerNullcline KM z₀ e₀ (w t))|
        * ((z₀ + e₀) / (KM + (z₀ + e₀)) * k₂ * lambdaZ KM z₀ e₀))
        * (k₁ * phi KM z₀ e₀)
      ≤ ((k₁ * phi KM z₀ e₀)
        * (c t - lowerNullcline KM z₀ e₀ (w t)) ^ 2) * (k₁ * phi KM z₀ e₀)
        + ((z₀ + e₀) / (KM + (z₀ + e₀)) * k₂ * lambdaZ KM z₀ e₀) ^ 2 := by
    nlinarith [hsq, hE2, sq_nonneg (k₁ * phi KM z₀ e₀)]
  linarith [hT1δ, hT2δ, hYmul]

/-- Decay estimate for right-differentiable functions: if `V' ≤ -λ V + M` on `[0, T]`
with `λ > 0` and `M ≥ 0`, then `V t ≤ V 0 * exp (-λ t) + M / λ`. -/
private theorem le_of_decay_within {V F : ℝ → ℝ} {lam M T : ℝ}
    (hlam : 0 < lam) (hM : 0 ≤ M)
    (hV : ∀ r ∈ Set.Ico 0 T, HasDerivWithinAt V (F r) (Set.Ici r) r)
    (hcont : ContinuousOn V (Set.Icc 0 T))
    (hle : ∀ r ∈ Set.Ico 0 T, F r ≤ -lam * V r + M) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    V t ≤ V 0 * Real.exp (-lam * t) + M / lam := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hBat : ∀ r : ℝ, HasDerivAt
      (fun r => V 0 * Real.exp (-lam * r) + M / lam + δ)
      (V 0 * (Real.exp (-lam * r) * (-lam * 1))) r := by
    intro r
    exact (((((hasDerivAt_id' r).const_mul (-lam)).exp.const_mul (V 0)).add_const
      (M / lam)).add_const δ)
  have hB : ContinuousOn (fun r => V 0 * Real.exp (-lam * r) + M / lam + δ)
      (Set.Icc 0 T) := by
    intro r _
    exact (hBat r).continuousAt.continuousWithinAt
  have hB' : ∀ r ∈ Set.Ico 0 T, HasDerivWithinAt
      (fun r => V 0 * Real.exp (-lam * r) + M / lam + δ)
      (V 0 * (Real.exp (-lam * r) * (-lam * 1))) (Set.Ici r) r := by
    intro r _
    exact (hBat r).hasDerivWithinAt
  have ha : V 0 ≤ V 0 * Real.exp (-lam * 0) + M / lam + δ := by
    simp only [mul_zero, Real.exp_zero, mul_one]
    have hMlam : 0 ≤ M / lam := div_nonneg hM hlam.le
    linarith
  have bound : ∀ r ∈ Set.Ico 0 T,
      V r = V 0 * Real.exp (-lam * r) + M / lam + δ →
      F r < V 0 * (Real.exp (-lam * r) * (-lam * 1)) := by
    intro r hr heq
    have h1 := hle r hr
    rw [heq] at h1
    have hlam' : lam ≠ 0 := ne_of_gt hlam
    have hBeq : V 0 * (Real.exp (-lam * r) * (-lam * 1))
        = -lam * (V 0 * Real.exp (-lam * r) + M / lam + δ) + M + lam * δ := by
      field_simp
      ring
    rw [hBeq]
    have hpos : 0 < lam * δ := mul_pos hlam hδ
    linarith
  have hle2 := image_le_of_deriv_right_lt_deriv_boundary' (f := V) (f' := F)
    (a := 0) (b := T)
    (B := fun r => V 0 * Real.exp (-lam * r) + M / lam + δ)
    (B' := fun r => V 0 * (Real.exp (-lam * r) * (-lam * 1)))
    hcont hV ha hB hB' bound ht
  exact hle2

/-- For intermolecular autocatalytic zymogen activation with positive mass-action rate
constants and nonnegative concentration totals, every solution initially in `Λ*` satisfies
`(c(t) - h⁻(w(t)))² ≤ (c(0) - h⁻(w(0)))² exp(-k₁ φ t) + ε² λ_Z²` for every `t ≥ 0`.
The error is the vertical complex-coordinate deviation from the QSS manifold. No smallness
assumption on `ε`, zero initial complex, or subsequent region-membership hypothesis is needed.

Source: J. Eilertsen, M. A. Tyczynska and S. Schnell, "Hunting ε: The Origin and Validity of
Quasi-Steady-State Reductions in Enzyme Kinetics", SIAM Journal on Applied Dynamical Systems
20 (2021), 2450–2481, https://doi.org/10.1137/20m135073x;
preprint arXiv:2109.03957 (2021), https://doi.org/10.48550/arXiv.2109.03957. -/
public theorem qss_error_sq_le (k₁ kb k₂ z₀ e₀ : ℝ) (w c : ℝ → ℝ)
    (hk₁ : 0 < k₁) (hkb : 0 < kb) (hk₂ : 0 < k₂)
    (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀)
    (hsol : IsReducedSolution k₁ kb k₂ z₀ e₀ w c)
    (hinit : (w 0, c 0) ∈ refinedRegion (michaelisConstant k₁ kb k₂) z₀ e₀) :
    let KM := michaelisConstant k₁ kb k₂
    let φ := phi KM z₀ e₀
    let bound := lambdaZ KM z₀ e₀
    let ε := singularPerturbationParameter k₁ kb k₂ z₀ e₀
    ∀ t : ℝ, 0 ≤ t →
      (c t - lowerNullcline KM z₀ e₀ (w t)) ^ 2 ≤
        (c 0 - lowerNullcline KM z₀ e₀ (w 0)) ^ 2 * Real.exp (-(k₁ * φ) * t) +
          ε ^ 2 * bound ^ 2
    := by
  change ∀ t : ℝ, 0 ≤ t →
    (c t - lowerNullcline (michaelisConstant k₁ kb k₂) z₀ e₀ (w t)) ^ 2 ≤
      (c 0 - lowerNullcline (michaelisConstant k₁ kb k₂) z₀ e₀ (w 0)) ^ 2 *
        Real.exp (-(k₁ * phi (michaelisConstant k₁ kb k₂) z₀ e₀) * t) +
        (singularPerturbationParameter k₁ kb k₂ z₀ e₀) ^ 2 *
          (lambdaZ (michaelisConstant k₁ kb k₂) z₀ e₀) ^ 2
  intro t ht
  have hKM : k₁ * michaelisConstant k₁ kb k₂ = kb + k₂ := by
    unfold michaelisConstant
    field_simp
  have hKMpos : 0 < michaelisConstant k₁ kb k₂ :=
    michaelisConstant_pos hk₁ hkb hk₂
  have hphi : 0 < phi (michaelisConstant k₁ kb k₂) z₀ e₀ :=
    phi_pos hKMpos hz₀ he₀
  have hδ : 0 < k₁ * phi (michaelisConstant k₁ kb k₂) z₀ e₀ := mul_pos hk₁ hphi
  have hmem : ∀ s, 0 ≤ s → (w s, c s)
      ∈ refinedRegion (michaelisConstant k₁ kb k₂) z₀ e₀ :=
    fun s hs => mem_refinedRegion w c hk₁ hkb hk₂ hz₀ he₀ hsol hinit hs
  have hV0 : ∀ s, 0 ≤ s → HasDerivWithinAt
      (fun t => (c t - lowerNullcline (michaelisConstant k₁ kb k₂) z₀ e₀ (w t)) ^ 2)
      (2 * (c s - lowerNullcline (michaelisConstant k₁ kb k₂) z₀ e₀ (w s)) *
        (complexRate k₁ kb k₂ (z₀ - w s - c s) (c s) (e₀ + w s - c s)
          - ((z₀ - e₀ - 2 * w s)
            / Real.sqrt (disc (michaelisConstant k₁ kb k₂) z₀ e₀ (w s)))
            * (k₂ * c s)))
      (Set.Ici 0) s := by
    intro s hs
    exact hasDerivWithinAt_errSq (fun t ht => (hsol t ht).1)
      (fun t ht => (hsol t ht).2)
      (fun t ht => disc_pos hKMpos (by linarith)) hs
  have hV : ∀ r ∈ Set.Ico 0 t, HasDerivWithinAt
      (fun t => (c t - lowerNullcline (michaelisConstant k₁ kb k₂) z₀ e₀ (w t)) ^ 2)
      (2 * (c r - lowerNullcline (michaelisConstant k₁ kb k₂) z₀ e₀ (w r)) *
        (complexRate k₁ kb k₂ (z₀ - w r - c r) (c r) (e₀ + w r - c r)
          - ((z₀ - e₀ - 2 * w r)
            / Real.sqrt (disc (michaelisConstant k₁ kb k₂) z₀ e₀ (w r)))
            * (k₂ * c r)))
      (Set.Ici r) r := by
    intro r hr
    have hsub : Set.Ici r ⊆ Set.Ici 0 := Set.Ici_subset_Ici.mpr hr.1
    exact HasFDerivWithinAt.mono (hV0 r hr.1) hsub
  have hcont : ContinuousOn
      (fun t => (c t - lowerNullcline (michaelisConstant k₁ kb k₂) z₀ e₀ (w t)) ^ 2)
      (Set.Icc 0 t) := by
    intro s hs
    have hsub : Set.Icc 0 t ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
    exact (HasFDerivWithinAt.mono (hV0 s hs.1) hsub).continuousWithinAt
  have hle : ∀ r ∈ Set.Ico 0 t,
      (2 * (c r - lowerNullcline (michaelisConstant k₁ kb k₂) z₀ e₀ (w r)) *
        (complexRate k₁ kb k₂ (z₀ - w r - c r) (c r) (e₀ + w r - c r)
          - ((z₀ - e₀ - 2 * w r)
            / Real.sqrt (disc (michaelisConstant k₁ kb k₂) z₀ e₀ (w r)))
            * (k₂ * c r)))
      ≤ -(k₁ * phi (michaelisConstant k₁ kb k₂) z₀ e₀)
        * (c r - lowerNullcline (michaelisConstant k₁ kb k₂) z₀ e₀ (w r)) ^ 2
        + (((z₀ + e₀) / (michaelisConstant k₁ kb k₂ + (z₀ + e₀)) * k₂
          * lambdaZ (michaelisConstant k₁ kb k₂) z₀ e₀) ^ 2
          / (k₁ * phi (michaelisConstant k₁ kb k₂) z₀ e₀)) := by
    intro r hr
    have hm := hmem r hr.1
    obtain ⟨⟨hw0', hc0', _, _, hcz⟩, hcL'⟩ := hm
    have hw0 : 0 ≤ w r := hw0'
    have hc0 : 0 ≤ c r := hc0'
    have hcL : c r ≤ lambdaZ (michaelisConstant k₁ kb k₂) z₀ e₀ := hcL'
    have hcz' : c r ≤ z₀ - w r := hcz
    have hwz : w r ≤ z₀ := by linarith
    exact errSq_deriv_le hk₁ hk₂ hKM hKMpos hz₀ he₀ hw0 hwz hc0 hcL
  have hM : 0 ≤ (((z₀ + e₀) / (michaelisConstant k₁ kb k₂ + (z₀ + e₀)) * k₂
      * lambdaZ (michaelisConstant k₁ kb k₂) z₀ e₀) ^ 2
      / (k₁ * phi (michaelisConstant k₁ kb k₂) z₀ e₀)) :=
    div_nonneg (sq_nonneg _) hδ.le
  have hfin := le_of_decay_within
    (V := fun t => (c t
      - lowerNullcline (michaelisConstant k₁ kb k₂) z₀ e₀ (w t)) ^ 2)
    (F := fun r => 2 * (c r - lowerNullcline (michaelisConstant k₁ kb k₂) z₀ e₀ (w r)) *
      (complexRate k₁ kb k₂ (z₀ - w r - c r) (c r) (e₀ + w r - c r)
        - ((z₀ - e₀ - 2 * w r)
          / Real.sqrt (disc (michaelisConstant k₁ kb k₂) z₀ e₀ (w r)))
          * (k₂ * c r)))
    (lam := k₁ * phi (michaelisConstant k₁ kb k₂) z₀ e₀)
    (M := ((z₀ + e₀) / (michaelisConstant k₁ kb k₂ + (z₀ + e₀)) * k₂
      * lambdaZ (michaelisConstant k₁ kb k₂) z₀ e₀) ^ 2
      / (k₁ * phi (michaelisConstant k₁ kb k₂) z₀ e₀))
    (T := t) hδ hM hV hcont hle (⟨ht, le_rfl⟩ : t ∈ Set.Icc 0 t)
  have hMeq : ((((z₀ + e₀) / (michaelisConstant k₁ kb k₂ + (z₀ + e₀)) * k₂
      * lambdaZ (michaelisConstant k₁ kb k₂) z₀ e₀) ^ 2
      / (k₁ * phi (michaelisConstant k₁ kb k₂) z₀ e₀))
      / (k₁ * phi (michaelisConstant k₁ kb k₂) z₀ e₀))
      = (singularPerturbationParameter k₁ kb k₂ z₀ e₀) ^ 2 *
        (lambdaZ (michaelisConstant k₁ kb k₂) z₀ e₀) ^ 2 := by
    have hk₁' : k₁ ≠ 0 := ne_of_gt hk₁
    have hphine : phi (michaelisConstant k₁ kb k₂) z₀ e₀ ≠ 0 := ne_of_gt hphi
    have hSne : michaelisConstant k₁ kb k₂ + (z₀ + e₀) ≠ 0 :=
      ne_of_gt (by linarith [hKMpos, hz₀, he₀])
    have hδne : k₁ * phi (michaelisConstant k₁ kb k₂) z₀ e₀ ≠ 0 := ne_of_gt hδ
    unfold singularPerturbationParameter
    field_simp
  rw [hMeq] at hfin
  exact hfin

end WantedExt.Biology.AutocatalyticZymogenActivationWanted
