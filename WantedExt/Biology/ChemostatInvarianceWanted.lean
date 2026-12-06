/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.Chemostat

@[expose] public section

namespace WantedExt.Biology.ChemostatInvarianceWanted

open Set
open Domains.Biology.Dynamics.Chemostat (vectorField substrateEquivalent)
open MathlibExt.Biology.Dynamics.MichaelisMenten (mmRate)

/-- **Forward invariance and global existence for the chemostat.** For positive dilution `D`,
yield `y` and Monod parameters `μm`, `Ks`, nonnegative feed `Sf`, and every initial state with
nonnegative biomass and substrate, the chemostat with `μ(S) = μm S / (Ks + S)` and balances
`X' = (μ(S) - D) X`, `S' = D (Sf - S) - μ(S) X / y`, without death or maintenance terms,
has a solution for every `t ≥ 0`. Its biomass and substrate remain nonnegative, and its
substrate equivalent `Z = S + X / y` satisfies `Z(t) ≤ max (Z(0)) Sf` for every `t ≥ 0`.
The same bounds hold for every solution on an interval containing zero in the natural domain
`S > -Ks`; this domain condition excludes the pole of the Monod law. Derivatives are taken
within the stated time set, including the right derivative at zero on `[0, ∞)`.

Sources: J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
2nd ed., paperback, seventh printing (November 2026), Nob Hill Publishing, §10.5,
Eq. (10.18), p. 596, https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/;
H. L. Smith and P. Waltman, *The Theory of the Chemostat: Dynamics of Microbial Competition*,
Cambridge University Press, 1995, Chapter 1. -/
public theorem_wanted exists_forward_monod_solution (D y μm Ks Sf : ℝ)
    (hD : 0 < D) (hy : 0 < y) (hμm : 0 < μm) (hKs : 0 < Ks) (hSf : 0 ≤ Sf)
    (x₀ : Fin 2 → ℝ) (hX₀ : 0 ≤ x₀ 0) (hS₀ : 0 ≤ x₀ 1) :
    (∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧
      IsIntegralCurveOn x (fun _ ↦ vectorField (mmRate μm Ks) D Sf y) (Ici 0) ∧
      ∀ t ≥ 0, 0 ≤ x t 0 ∧ 0 ≤ x t 1 ∧
        substrateEquivalent y (x t) ≤ max (substrateEquivalent y x₀) Sf) ∧
    (∀ (I : Set ℝ) (x : ℝ → Fin 2 → ℝ), I.OrdConnected → 0 ∈ I → x 0 = x₀ →
      IsIntegralCurveOn x (fun _ ↦ vectorField (mmRate μm Ks) D Sf y) I →
      (∀ t ∈ I, 0 ≤ t → -Ks < x t 1) →
      ∀ t ∈ I, 0 ≤ t → 0 ≤ x t 0 ∧ 0 ≤ x t 1 ∧
        substrateEquivalent y (x t) ≤ max (substrateEquivalent y x₀) Sf)

end WantedExt.Biology.ChemostatInvarianceWanted
