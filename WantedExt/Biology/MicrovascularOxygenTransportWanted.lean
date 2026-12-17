/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Extr

/-!
# Microvascular oxygen transport: the Krogh–Erlang tissue cylinder

Formal target statements for Krogh's tissue cylinder theorem (Krogh 1919, with the radial formula
due to A. K. Erlang). A capillary of radius `rc > 0` supplies a coaxial sleeve of respiring tissue
of outer radius `R > rc`. The tissue has Krogh oxygen permeability `K > 0` (diffusivity times
solubility) and consumes oxygen at the uniform zero-order rate `M > 0`; the oxygen partial
pressure equals `pc` at the capillary wall, and the radial flux vanishes at the outer boundary.
The steady axisymmetric diffusion–consumption boundary value problem

  `(K / r) * d/dr (r * dp/dr) = M` for `rc < r < R`, `p rc = pc`, `dp/dr (R) = 0`

has the unique solution

  `p r = pc - (M / (4 * K)) * (2 * R ^ 2 * log (r / rc) - (r ^ 2 - rc ^ 2))`,

which is strictly decreasing on `[rc, R]` and so attains its minimum at the outer boundary (the
lethal corner). The value there is `pc - (M / (4 * K)) * Φ R` with
`Φ R = 2 * R ^ 2 * log (R / rc) - (R ^ 2 - rc ^ 2)`; it is positive exactly when `R` lies below the
critical radius `Rmax`, the unique root `Rmax > rc` of `Φ Rmax = 4 * K * pc / M`, and it vanishes
exactly at `R = Rmax`.

The differential equation is stated in flux form: for the radial gradient `w = dp/dr`, the function
`s ↦ s * w s` has derivative `r * M / K` at `r`, which for `r > 0` and `K ≠ 0` is the equation
`(K / r) * d/dr (r * w r) = M`. In the uniqueness statement the gradient is a derivative of the
profile within `[rc, R]`, so the outer condition `w R = 0` constrains a one-sided derivative.

## References

- A. Krogh, *The number and distribution of capillaries in muscles with calculations of the oxygen
  pressure head necessary for supplying the tissue*, J. Physiol. 52 (1919), 409–415.
- A. S. Popel, *Theory of oxygen transport to tissue*, Crit. Rev. Biomed. Eng. 17 (1989), 257–321.
-/

@[expose] public section

namespace WantedExt.Biology.MicrovascularOxygenTransportWanted

/-- **Krogh's tissue cylinder theorem: the Krogh–Erlang oxygen profile, as a statement to prove.**
Let $r_c > 0$ be the capillary radius, $R > r_c$ the outer radius of the tissue cylinder, $K > 0$
the Krogh oxygen permeability, $M > 0$ the oxygen consumption rate and $p_c$ a real number (the
partial pressure at the capillary wall). Let
$$p(r) = p_c - \frac{M}{4K}\Bigl(2R^2 \log\frac{r}{r_c} - (r^2 - r_c^2)\Bigr), \qquad
w(r) = -\frac{M}{2K}\Bigl(\frac{R^2}{r} - r\Bigr).$$
Then:

1. for every $r > 0$, $p$ is differentiable at $r$ with $p'(r) = w(r)$, and $s \mapsto s\,w(s)$ is
   differentiable at $r$ with derivative $rM/K$;
2. $p(r_c) = p_c$ and $w(R) = 0$;
3. if $v, u \colon \mathbb{R} \to \mathbb{R}$ are such that at every $r \in [r_c, R]$ the
   function $v$ has derivative $u(r)$ relative to $[r_c, R]$ (one-sided at the endpoints),
   $s \mapsto s\,u(s)$ is differentiable with derivative $rM/K$ at every $r \in (r_c, R)$,
   $v(r_c) = p_c$ and $u(R) = 0$, then $v(r) = p(r)$ for every $r \in [r_c, R]$;
4. $p$ is strictly decreasing on $[r_c, R]$;
5. $p$ attains its minimum over $[r_c, R]$ at $r = R$.

Source: A. Krogh, *The number and distribution of capillaries in muscles with calculations of the
oxygen pressure head necessary for supplying the tissue*, J. Physiol. 52 (1919), 409–415 (not read;
unverified); A. S. Popel, *Theory of oxygen transport to tissue*, Crit. Rev. Biomed. Eng. 17
(1989), 257–321 (not read; unverified). The sources do not prove the uniqueness clause with
one-sided endpoint derivatives as stated. -/
theorem_wanted krogh_erlang_tissue_cylinder_profile
    (pc M K rc R : ℝ) (hrc : 0 < rc) (hrcR : rc < R) (hK : 0 < K) (hM : 0 < M) :
    let p : ℝ → ℝ := fun r =>
      pc - M / (4 * K) * (2 * R ^ 2 * Real.log (r / rc) - (r ^ 2 - rc ^ 2))
    let w : ℝ → ℝ := fun r => -(M / (2 * K)) * (R ^ 2 / r - r)
    (∀ r : ℝ, 0 < r →
      HasDerivAt p (w r) r ∧ HasDerivAt (fun s => s * w s) (r * M / K) r) ∧
    p rc = pc ∧
    w R = 0 ∧
    (∀ v u : ℝ → ℝ,
      (∀ r ∈ Set.Icc rc R, HasDerivWithinAt v (u r) (Set.Icc rc R) r) →
      (∀ r ∈ Set.Ioo rc R, HasDerivAt (fun s => s * u s) (r * M / K) r) →
      v rc = pc → u R = 0 →
      ∀ r ∈ Set.Icc rc R, v r = p r) ∧
    StrictAntiOn p (Set.Icc rc R) ∧
    IsMinOn p (Set.Icc rc R) R

/-- **Krogh–Erlang critical anoxic tissue radius, as a statement to prove.**
Let $r_c > 0$, $K > 0$, $M > 0$ and $p_c > 0$, and let $\Phi(R) = 2R^2 \log(R/r_c) - (R^2 - r_c^2)$.
Then:

1. $\Phi$ is strictly increasing on $[r_c, \infty)$;
2. there is a unique $R_{\max} > r_c$ with $\Phi(R_{\max}) = 4Kp_c/M$;
3. for every such $R_{\max}$ and every $R > r_c$, the Krogh–Erlang partial pressure at the outer
   boundary of the cylinder of outer radius $R$, $p_c - \frac{M}{4K}\Phi(R)$, is positive if and
   only if $R < R_{\max}$, and zero if and only if $R = R_{\max}$.

Source: A. Krogh, *The number and distribution of capillaries in muscles with calculations of the
oxygen pressure head necessary for supplying the tissue*, J. Physiol. 52 (1919), 409–415 (not read;
unverified); A. S. Popel, *Theory of oxygen transport to tissue*, Crit. Rev. Biomed. Eng. 17
(1989), 257–321 (not read; unverified). The sources do not prove the strict monotonicity of $\Phi$
on $[r_c, \infty)$ or the existence and uniqueness of $R_{\max}$ in this exact form. -/
theorem_wanted krogh_erlang_critical_radius
    (pc M K rc : ℝ) (hpc : 0 < pc) (hM : 0 < M) (hK : 0 < K) (hrc : 0 < rc) :
    let Φ : ℝ → ℝ := fun R => 2 * R ^ 2 * Real.log (R / rc) - (R ^ 2 - rc ^ 2)
    StrictMonoOn Φ (Set.Ici rc) ∧
    (∃! Rmax : ℝ, rc < Rmax ∧ Φ Rmax = 4 * K * pc / M) ∧
    ∀ Rmax : ℝ, rc < Rmax → Φ Rmax = 4 * K * pc / M →
      ∀ R : ℝ, rc < R →
        (0 < pc - M / (4 * K) * Φ R ↔ R < Rmax) ∧
        (pc - M / (4 * K) * Φ R = 0 ↔ R = Rmax)

end WantedExt.Biology.MicrovascularOxygenTransportWanted
