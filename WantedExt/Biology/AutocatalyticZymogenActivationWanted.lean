/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MichaelisMenten
public import Mathlib.Analysis.Real.Sqrt

/-! # Quasi-steady-state error in autocatalytic zymogen activation -/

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

/-- For intermolecular autocatalytic zymogen activation with positive mass-action rate
constants and nonnegative concentration totals, every solution initially in `Λ*` satisfies
`(c(t) - h⁻(w(t)))² ≤ (c(0) - h⁻(w(0)))² exp(-k₁ φ t) + ε² λ_Z²` for every `t ≥ 0`.
The error is the vertical complex-coordinate deviation from the QSS manifold. No smallness
assumption on `ε`, zero initial complex, or subsequent region-membership hypothesis is needed.

Source: J. Eilertsen, M. A. Tyczynska and S. Schnell, "Hunting ε: The Origin and Validity of
Quasi-Steady-State Reductions in Enzyme Kinetics", SIAM Journal on Applied Dynamical Systems
20 (2021), 2450–2481, https://doi.org/10.1137/20m135073x;
preprint arXiv:2109.03957 (2021), https://doi.org/10.48550/arXiv.2109.03957. -/
public theorem_wanted qss_error_sq_le (k₁ kb k₂ z₀ e₀ : ℝ) (w c : ℝ → ℝ)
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

end WantedExt.Biology.AutocatalyticZymogenActivationWanted
