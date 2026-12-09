/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.LevinsNetwork
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Analysis.Calculus.Deriv.Prod


/-!
# NIMFA equations and their steady states

For a finite simple undirected graph, infection rate `β > 0` and recovery rate `δ > 0`,
`nimfa_equations` identifies the network Levins system with the coordinate NIMFA equations
and proves the steady-state formula for every real-valued equilibrium. The denominator is
nonzero by the equilibrium equation and `δ > 0`.

Source: B. Prasse and P. Van Mieghem, "Time-dependent solution of the NIMFA equations around
the epidemic threshold", Journal of Mathematical Biology 81 (2020), 1299–1355,
https://doi.org/10.1007/s00285-020-01542-6, Section 1 (Definition 1 and equation (1), the
homogeneous NIMFA (4), and the steady state of Definition 2, equation (3)).
-/

@[expose] public section

namespace Domains.Biology.NIMFASpectralThresholdNimfaEquations

open Matrix MathlibExt.Biology.Ecology

open Classical in
/-- **NIMFA equations and their steady states.** For a finite simple undirected graph with
adjacency matrix `A`, infection rate `β > 0` and recovery rate
`δ > 0`, put `τ = β / δ`. The NIMFA system is `LevinsNetwork.IsSolution (β • A) (fun _ => δ)`
(the network Levins model with colonization matrix `β • A` and extinction rates `δ`): a
function `v` solves it if and only if, for every `t ≥ 0` and every node `i`,
`v̇ᵢ = -δ vᵢ + β (1 - vᵢ) ∑ⱼ aᵢⱼ vⱼ`. Every equilibrium `E` satisfies
`Eᵢ = 1 - 1 / (1 + τ ∑ⱼ aᵢⱼ Eⱼ)` for every `i`.

Solutions are defined for all nonnegative times, with the two-sided derivative of
`LevinsNetwork.IsSolution` at every `t ≥ 0`, including `t = 0`.

Source: B. Prasse and P. Van Mieghem, "Time-dependent solution of the NIMFA equations around
the epidemic threshold", Journal of Mathematical Biology 81 (2020), 1299–1355,
https://doi.org/10.1007/s00285-020-01542-6, Section 1 (Definition 1 and equation (1), the
homogeneous NIMFA (4), and the steady state of Definition 2, equation (3)). -/
public theorem nimfa_equations {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (β δ : ℝ) (hβ : 0 < β) (hδ : 0 < δ) :
    let A := G.adjMatrix ℝ
    let C := β • A
    let e := fun _ : V => δ
    let τ := β / δ
    (∀ v : ℝ → V → ℝ, LevinsNetwork.IsSolution C e v ↔
      ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => v s i)
        (-δ * v t i + β * (1 - v t i) * ∑ j, A i j * v t j) t) ∧
    (∀ E : V → ℝ, LevinsNetwork.field C e E = 0 →
      ∀ i, E i = 1 - 1 / (1 + τ * ∑ j, A i j * E j))
    := by
  dsimp only
  have _ := hβ
  have hfield (p : V → ℝ) (i : V) :
      LevinsNetwork.field (β • G.adjMatrix ℝ) (fun _ => δ) p i =
        -δ * p i + β * (1 - p i) * ∑ j, G.adjMatrix ℝ i j * p j := by
    unfold LevinsNetwork.field
    rw [smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
    ring
  constructor
  · intro v
    constructor
    · intro hv t ht i
      simpa only [hfield] using (hasDerivAt_pi.mp (hv.hasDerivAt t ht) i)
    · intro hv
      refine ⟨fun t ht => hasDerivAt_pi.mpr fun i => ?_⟩
      simpa only [hfield] using hv t ht i
  · intro E hE i
    have hi := congrFun hE i
    rw [hfield] at hi
    change -δ * E i + β * (1 - E i) * ∑ j, G.adjMatrix ℝ i j * E j = 0 at hi
    have hδ0 : δ ≠ 0 := ne_of_gt hδ
    have heq : (1 + β / δ * ∑ j, G.adjMatrix ℝ i j * E j) * (1 - E i) = 1 := by
      field_simp
      nlinarith [hi]
    have hden : 1 + β / δ * ∑ j, G.adjMatrix ℝ i j * E j ≠ 0 := by
      intro h
      rw [h, zero_mul] at heq
      norm_num at heq
    have hdiv : 1 - E i = 1 / (1 + β / δ * ∑ j, G.adjMatrix ℝ i j * E j) :=
      (eq_div_iff hden).mpr (by nlinarith [heq])
    linarith

end Domains.Biology.NIMFASpectralThresholdNimfaEquations
