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
enzyme–inhibitor dissociation constant `K_I = k₋₃/k₃` (`inhibitorDissociation`).

The network, its mass-action field and the Michaelis constant are the shared definitions of
`MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork` and
`MathlibExt.Biology.Dynamics.MichaelisMenten`; the substrate and complex rates are the shared
`substrateRate` and `complexRate`. Deleting `I` and `EI` gives back the Michaelis–Menten
system `MichaelisMenten.IsSolution` with `kb = k₋₁`: with `i ≡ y ≡ 0` the `s`, `c`, `e`, `p`
fields below are syntactically the Michaelis–Menten fields, since the inhibitor complex rate
vanishes. This reduction is recorded in the docstrings, not as a separate theorem.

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

@[expose] public section

namespace WantedExt.Biology.CompetitiveInhibitionWanted

open MathlibExt.Biology.Dynamics.MichaelisMenten
open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- The six species of the competitive-inhibition mechanism: substrate, inhibitor, free
enzyme, enzyme–substrate complex, enzyme–inhibitor complex, product. -/
inductive Species : Type
  | S | I | E | ES | EI | P
  deriving DecidableEq

instance : Fintype Species where
  elems := {.S, .I, .E, .ES, .EI, .P}
  complete := fun x => by cases x <;> simp

/-- The five reactions of the competitive-inhibition mechanism: substrate binding, substrate
unbinding, catalysis, inhibitor binding, inhibitor unbinding. -/
inductive Reaction : Type
  | bindS | unbindS | catalysis | bindI | unbindI
  deriving DecidableEq

instance : Fintype Reaction where
  elems := {.bindS, .unbindS, .catalysis, .bindI, .unbindI}
  complete := fun x => by cases x <;> simp

/-- The competitive-inhibition reaction network `E + S ⇌ ES → E + P`, `E + I ⇌ EI`:
substrate and inhibitor bind only the free enzyme and never together. -/
def competitiveInhibition : ReactionNetwork Species Reaction where
  src := fun r s => match r, s with
    | .bindS, .S => 1
    | .bindS, .E => 1
    | .unbindS, .ES => 1
    | .catalysis, .ES => 1
    | .bindI, .E => 1
    | .bindI, .I => 1
    | .unbindI, .EI => 1
    | _, _ => 0
  prod := fun r s => match r, s with
    | .bindS, .ES => 1
    | .unbindS, .S => 1
    | .unbindS, .E => 1
    | .catalysis, .E => 1
    | .catalysis, .P => 1
    | .bindI, .EI => 1
    | .unbindI, .E => 1
    | .unbindI, .I => 1
    | _, _ => 0

/-- The rate constants of the five reactions: `k₁`, `k₋₁`, `k₂`, `k₃`, `k₋₃`. -/
def rateConstants (k₁ kb k₂ k₃ kb₃ : ℝ) : Reaction → ℝ
  | .bindS => k₁
  | .unbindS => kb
  | .catalysis => k₂
  | .bindI => k₃
  | .unbindI => kb₃

/-- The mass-action rate of the free inhibitor, `i' = -k₃ e i + k₋₃ y`. -/
def inhibitorRate (k₃ kb₃ i y e : ℝ) : ℝ :=
  -k₃ * e * i + kb₃ * y

/-- The mass-action rate of the enzyme–inhibitor complex, `y' = k₃ e i - k₋₃ y`. -/
def inhibitorComplexRate (k₃ kb₃ i y e : ℝ) : ℝ :=
  k₃ * e * i - kb₃ * y

/-- A solution of the competitive-inhibition mass-action system on `[0, ∞)`:
`s' = -k₁ e s + k₋₁ c`, `i' = -k₃ e i + k₋₃ y`, `p' = k₂ c`,
`c' = k₁ e s - (k₋₁ + k₂) c`, `y' = k₃ e i - k₋₃ y`, `e' = -c' - y'`.
Deleting `I` and `EI` gives back `MichaelisMenten.IsSolution` with `kb = k₋₁`. -/
structure IsSolution (k₁ kb k₂ k₃ kb₃ : ℝ) (s i e c y p : ℝ → ℝ) : Prop where
  hasDerivAt_substrate : ∀ t, 0 ≤ t → HasDerivAt s (substrateRate k₁ kb (s t) (c t) (e t)) t
  hasDerivAt_inhibitor : ∀ t, 0 ≤ t → HasDerivAt i (inhibitorRate k₃ kb₃ (i t) (y t) (e t)) t
  hasDerivAt_complex : ∀ t, 0 ≤ t →
    HasDerivAt c (complexRate k₁ kb k₂ (s t) (c t) (e t)) t
  hasDerivAt_inhibitorComplex : ∀ t, 0 ≤ t →
    HasDerivAt y (inhibitorComplexRate k₃ kb₃ (i t) (y t) (e t)) t
  hasDerivAt_enzyme : ∀ t, 0 ≤ t →
    HasDerivAt e (-complexRate k₁ kb k₂ (s t) (c t) (e t) -
      inhibitorComplexRate k₃ kb₃ (i t) (y t) (e t)) t
  hasDerivAt_product : ∀ t, 0 ≤ t → HasDerivAt p (k₂ * c t) t

/-- The substrate dissociation constant `K_S = k₋₁/k₁`. Meaningful for `k₁ > 0`. -/
noncomputable def substrateDissociation (k₁ kb : ℝ) : ℝ :=
  kb / k₁

/-- The enzyme–inhibitor dissociation constant `K_I = k₋₃/k₃`. Meaningful for `k₃ > 0`. -/
noncomputable def inhibitorDissociation (k₃ kb₃ : ℝ) : ℝ :=
  kb₃ / k₃

/-- **Mass-action system of the competitive-inhibition mechanism** (Eilertsen, Schnell and
Walcher 2023, §6.3, Eqs. (74)–(75)). With `k₁, k₂, k₃, k₋₃ > 0` and `k₋₁ ≥ 0`, the
mass-action vector field of `competitiveInhibition` at each species is the rate of the
displayed system: `s' = -k₁ e s + k₋₁ c`, `i' = -k₃ e i + k₋₃ y`, `p' = k₂ c`,
`c' = k₁ e s - (k₋₁ + k₂) c`, `y' = k₃ e i - k₋₃ y`, `e' = -c' - y'`.

Source: J. Eilertsen, S. Schnell and S. Walcher, Bull. Math. Biol. 85 (2023), article 48,
Eqs. (74)–(75) of arXiv:2211.10836v2. -/
theorem_wanted massActionField_eq_rates (k₁ kb k₂ k₃ kb₃ : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hkb₃ : 0 < kb₃) (hkb : 0 ≤ kb)
    (x : Species → ℝ) :
    competitiveInhibition.massActionField (rateConstants k₁ kb k₂ k₃ kb₃) x Species.S =
      substrateRate k₁ kb (x Species.S) (x Species.ES) (x Species.E) ∧
    competitiveInhibition.massActionField (rateConstants k₁ kb k₂ k₃ kb₃) x Species.I =
      inhibitorRate k₃ kb₃ (x Species.I) (x Species.EI) (x Species.E) ∧
    competitiveInhibition.massActionField (rateConstants k₁ kb k₂ k₃ kb₃) x Species.E =
      (-complexRate k₁ kb k₂ (x Species.S) (x Species.ES) (x Species.E) -
        inhibitorComplexRate k₃ kb₃ (x Species.I) (x Species.EI) (x Species.E)) ∧
    competitiveInhibition.massActionField (rateConstants k₁ kb k₂ k₃ kb₃) x Species.ES =
      complexRate k₁ kb k₂ (x Species.S) (x Species.ES) (x Species.E) ∧
    competitiveInhibition.massActionField (rateConstants k₁ kb k₂ k₃ kb₃) x Species.EI =
      inhibitorComplexRate k₃ kb₃ (x Species.I) (x Species.EI) (x Species.E) ∧
    competitiveInhibition.massActionField (rateConstants k₁ kb k₂ k₃ kb₃) x Species.P =
      k₂ * x Species.ES

end WantedExt.Biology.CompetitiveInhibitionWanted
