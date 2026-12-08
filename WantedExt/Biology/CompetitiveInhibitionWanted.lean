/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The competitive-inhibition mechanism

The enzyme mechanism `E + S ⇌ ES → E + P`, `E + I ⇌ EI`, in which substrate and inhibitor
bind only the free enzyme and never together, with mass-action kinetics. The six species are
`S, I, E, ES, EI, P` (substrate, inhibitor, free enzyme, enzyme–substrate complex, dead-end
enzyme–inhibitor complex, product) with concentrations `s, i, e, c, y, p`; here `i` is the
free inhibitor and `i + y` the total inhibitor. The five reactions are

  `E + S → ES` (`k₁`), `ES → E + S` (`k₋₁`), `ES → E + P` (`k₂`),
  `E + I → EI` (`k₃`), `EI → E + I` (`k₋₃`),

with `k₁, k₂, k₃, k₋₃ > 0` and `k₋₁ ≥ 0` (`kb`, `kb₃` in Lean). Its mass-action vector field
gives the system

  `s' = -k₁ e s + k₋₁ c`, `i' = -k₃ e i + k₋₃ y`, `p' = k₂ c`,
  `c' = k₁ e s - (k₋₁ + k₂) c`, `y' = k₃ e i - k₋₃ y`, `e' = -c' - y'`.

Functions `s, i, e, c, y, p : ℝ → ℝ` solve the mechanism on `[0, ∞)` when they are
differentiable at every `t ≥ 0` with these derivatives (`IsSolution`). The constants of the
mechanism are the Michaelis constant `K_M = (k₋₁ + k₂)/k₁` (`michaelisConstant`), the
substrate dissociation constant `K_S = k₋₁/k₁` (`substrateDissociation`) and the
enzyme–inhibitor dissociation constant `K_I = k₋₃/k₃` (the mixed-inhibition module's `dissocEI`).

The network is defined in `Domains.Biology.CompetitiveInhibition`, and its mass-action field
and the Michaelis constant are the shared definitions of
`MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork` and
`MathlibExt.Biology.Dynamics.MichaelisMenten`; the substrate and complex rates are the shared
`substrateRate` and `complexRate`; the free inhibitor obeys the same binding law as the
substrate, so its rate is `substrateRate` with `k₃`, `k₋₃`. Remark (not proved here): with
`i ≡ y ≡ 0` the inhibitor rates vanish and the remaining conditions are those of the
Michaelis–Menten system with `kb = k₋₁`, once the vanishing inhibitor complex rate is
evaluated.

Sources: J. Eilertsen, S. Schnell and S. Walcher, "Natural parameter conditions for singular
perturbations of chemical and biochemical reaction networks", Bull. Math. Biol. 85 (2023),
article 48, https://doi.org/10.1007/s11538-023-01150-7; Section 6.3, Eqs. (74) and (75) of
arXiv:2211.10836v2 (2023), https://arxiv.org/abs/2211.10836v2 (the irreversible competitive
inhibition mechanism, its mass-action system with conservation laws, and the standard initial
data).
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MichaelisMenten
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Domains.Biology.CompetitiveInhibition

@[expose] public section

namespace WantedExt.Biology.CompetitiveInhibitionWanted

open MathlibExt.Biology.Dynamics.MichaelisMenten
open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- **Solution of the competitive-inhibition system.** Functions `ℝ → ℝ` with a
two-sided derivative at every `t ≥ 0`, `t = 0` included, satisfying
`s' = -k₁ e s + k₋₁ c`, `i' = -k₃ e i + k₋₃ y`, `p' = k₂ c`,
`c' = k₁ e s - (k₋₁ + k₂) c`, `y' = k₃ e i - k₋₃ y`, `e' = -c' - y'`.
The free inhibitor obeys the same binding law as the substrate. -/
structure IsSolution (k₁ kb k₂ k₃ kb₃ : ℝ) (s i e c y p : ℝ → ℝ) : Prop where
  hasDerivAt_substrate : ∀ t, 0 ≤ t → HasDerivAt s (substrateRate k₁ kb (s t) (c t) (e t)) t
  hasDerivAt_inhibitor : ∀ t, 0 ≤ t → HasDerivAt i (substrateRate k₃ kb₃ (i t) (y t) (e t)) t
  hasDerivAt_complex : ∀ t, 0 ≤ t →
    HasDerivAt c (complexRate k₁ kb k₂ (s t) (c t) (e t)) t
  hasDerivAt_inhibitorComplex : ∀ t, 0 ≤ t →
    HasDerivAt y (-substrateRate k₃ kb₃ (i t) (y t) (e t)) t
  hasDerivAt_enzyme : ∀ t, 0 ≤ t →
    HasDerivAt e (-complexRate k₁ kb k₂ (s t) (c t) (e t) +
      substrateRate k₃ kb₃ (i t) (y t) (e t)) t
  hasDerivAt_product : ∀ t, 0 ≤ t → HasDerivAt p (k₂ * c t) t

/-- The substrate dissociation constant `K_S = k₋₁/k₁`. Meaningful for `k₁ > 0`; for `k₁ = 0` the
definition reads the quotient as `0`. -/
noncomputable def substrateDissociation (k₁ kb : ℝ) : ℝ :=
  kb / k₁

end WantedExt.Biology.CompetitiveInhibitionWanted
