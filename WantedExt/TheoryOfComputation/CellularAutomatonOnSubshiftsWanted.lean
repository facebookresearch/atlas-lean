/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.SymbolicDynamics.CellularAutomatonOnSubshifts

public section

namespace MathlibExt.Dynamics.SymbolicDynamics

open _root_.SymbolicDynamics.FullShift

/-- A map between subshifts over a countable group with finite nonempty discrete alphabets
is a cellular automaton precisely when a total local rule on a finite memory set computes
its output at `g` from the coordinates `g * s`. For every such rule, the output depends only
on the translated pattern, every finite superset is a memory set with the restricted rule,
a memory set can contain the identity, and the same rule defines a full-shift extension.
Conversely, restriction of a full-shift cellular automaton mapping the source into the target
is a cellular automaton. Neither subshift nor the memory set is required to be nonempty.
The discrete topology is the standard alphabet topology in the source.

Source: T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*,
[arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §3.1, Definition 3.1,
equation (3.1), the ensuing remarks, and Remark 3.4. -/
theorem_wanted cellular_automaton_subshifts_wanted
    (G A B : Type*) [Group G] [Countable G] [Finite A] [Nonempty A]
    [Finite B] [Nonempty B] [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B]
    (X : MulSubshift A G) (Y : MulSubshift B G) (τ : X.carrier → Y.carrier) :
    (IsCellularAutomaton τ ↔
      ∃ (S : Finset G) (μ : (S → A) → B),
        ∀ (x : X.carrier) (g : G), (τ x).val g = μ (fun s => x.val (g * s.val))) ∧
    (∀ (S : Finset G) (μ : (S → A) → B),
      (∀ (x : X.carrier) (g : G), (τ x).val g = μ (fun s => x.val (g * s.val))) →
      IsMemorySet τ S ∧
      (∀ (x y : X.carrier) (g : G),
        y.val ∈ cylinder (S.map (Equiv.mulLeft g).toEmbedding) x.val →
          (τ x).val g = (τ y).val g) ∧
      (∀ (T : Finset G) (hST : S ⊆ T),
        IsMemorySet τ T ∧
        ∀ (x : X.carrier) (g : G),
          (τ x).val g = μ (fun s => (fun t : T => x.val (g * t.val)) ⟨s.val, hST s.property⟩)) ∧
      (∃ T : Finset G, IsMemorySet τ T ∧ 1 ∈ T) ∧
      ∃ F : (mulFullShift A G).carrier → (mulFullShift B G).carrier,
        IsMemorySet F S ∧
        (∀ (x : (mulFullShift A G).carrier) (g : G),
          (F x).val g = μ (fun s => x.val (g * s.val))) ∧
        ∀ x : X.carrier, (F ⟨x.val, Set.mem_univ _⟩).val = (τ x).val) ∧
    (IsCellularAutomaton τ ↔
      ∃ F : (mulFullShift A G).carrier → (mulFullShift B G).carrier,
        IsCellularAutomaton F ∧
        ∀ x : X.carrier, (F ⟨x.val, Set.mem_univ _⟩).val = (τ x).val)

end MathlibExt.Dynamics.SymbolicDynamics
