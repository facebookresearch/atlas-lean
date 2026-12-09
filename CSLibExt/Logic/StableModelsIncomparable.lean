/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.StableModelExistenceDefs
public import Mathlib.Order.Antichain

/-!
# Stable models are incomparable

## Main results

`MetaMathlibExt.Logic.StableModelsIncomparableWanted.isAntichain_stableModels` proves that
stable models of a finite ground normal logic program form an antichain under inclusion.
The proof uses reversed inclusion of reducts and the least-model property of Horn closure.

## References

- V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.),
  *Principles of Knowledge Representation*, CSLI Publications, 1996, pp. 69–127,
  https://www.cs.utexas.edu/~vl/papers/flp.ps, Proposition 3.1.
- P. Hitzler, *Operator-based semantics for logic programs*, lecture notes, TU Dresden,
  winter semester 2004/05, https://people.cs.ksu.edu/~hitzler/topics/teaching/ws04/plecture.pdf,
  Theorem 2.25(i) (the Gelfond–Lifschitz operator is antitonic).
-/

@[expose] public section

namespace MetaMathlibExt.Logic.StableModelsIncomparableWanted

open MetaMathlibExt.Complexity.NPComplete.StableModelExistence

/-- Stable models of a finite ground normal logic program form an antichain under inclusion:
if `X` and `Y` are stable models and `X ⊆ Y`, then `X = Y`.

Here `P : StableModelExistenceInstance` encodes the finite program as a list of rules over
natural-number atoms, and interpretations are finite sets of atoms. Stability uses the existing
least-model semantics of the Gelfond–Lifschitz reduct.

Sources: V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.),
*Principles of Knowledge Representation*, CSLI Publications, 1996, pp. 69–127, Proposition 3.1;
P. Hitzler, *Operator-based semantics for logic programs*, lecture notes, TU Dresden,
winter semester 2004/05, Theorem 2.25(i). -/
public theorem isAntichain_stableModels (P : StableModelExistenceInstance) :
    IsAntichain (fun X Y : Finset ℕ => X ⊆ Y) {M : Finset ℕ | IsStableModel P M}
    := by
  intro X hX Y hY hne hXY
  change Cslib.Algorithms.SAT.Horn.close (reduct P X) ∅ = X at hX
  change Cslib.Algorithms.SAT.Horn.close (reduct P Y) ∅ = Y at hY
  have hred : reduct P Y ⊆ reduct P X := by
    intro C hC
    simp only [reduct, List.mem_map, List.mem_filter, List.all_eq_true,
      decide_eq_true_eq] at hC ⊢
    obtain ⟨r, ⟨hrP, hrY⟩, rfl⟩ := hC
    exact ⟨r, ⟨hrP, fun c hc hcX ↦ hrY c hc (hXY hcX)⟩, rfl⟩
  have hclosed : Cslib.Algorithms.SAT.Horn.derive (reduct P Y) X ⊆ X := by
    intro a ha
    obtain ⟨C, hC, hbody, hhead⟩ := Cslib.Algorithms.SAT.Horn.mem_derive.mp ha
    have hderive := Cslib.Algorithms.SAT.Horn.derive_close_subset (reduct P X) ∅
    rw [hX] at hderive
    exact hderive (Cslib.Algorithms.SAT.Horn.mem_derive.mpr ⟨C, hred hC, hbody, hhead⟩)
  have hYX := Cslib.Algorithms.SAT.Horn.close_subset (Finset.empty_subset X) hclosed
  rw [hY] at hYX
  exact hne (Finset.Subset.antisymm hXY hYX)

end MetaMathlibExt.Logic.StableModelsIncomparableWanted
