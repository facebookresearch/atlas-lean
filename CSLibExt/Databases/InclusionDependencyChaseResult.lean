/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.InclusionDependencyChase

/-!
# The result of the chase for inclusion dependencies satisfies them

The last set of a finite chase sequence admits no applicable dependency, and the union of the
sets of an infinite chase sequence is closed under adding `new(σ, ū)` by fairness. Either way the
result satisfies every dependency.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>, Lemma 11.7 (p. 81).
-/

@[expose] public section

namespace Cslib.Databases.INDChase

variable {S : RelationalSchema} {C V : Type*}

/-- **The result of an infinite chase sequence satisfies its dependencies.** The union of the
sets of an infinite chase sequence of `I` under `deps` satisfies every inclusion dependency of
`deps`: an atom `R(ū)` of the union lies in some set of the sequence, and by fairness the atom
`new(σ, ū)` lies in a later one. -/
theorem InfiniteChaseSequence.holdsIn_result {deps : Set (IND S)} {I : FDChase.AtomSet S C V}
    (s : InfiniteChaseSequence deps I) {σ : IND S} (hσ : σ ∈ deps) : HoldsIn σ s.result := by
  refine holdsIn_of_forall_mem_newAtom fun ū hū => ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hū
  obtain ⟨j, -, hj⟩ := s.fair i σ hσ ū hi
  exact Set.mem_iUnion.mpr ⟨j, hj⟩

/-- **The result of the chase for inclusion dependencies satisfies them.** For a finite set of
atoms `I` and a set `deps` of inclusion dependencies, the result of every finite chase sequence
and the result of every infinite chase sequence of `I` under `deps` satisfy every dependency of
`deps`; for infinite sequences this uses their fairness.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>, Lemma 11.7 (p. 81). -/
theorem holdsIn_chase_result {deps : Set (IND S)} {I : FDChase.AtomSet S C V} :
    (∀ s : FiniteChaseSequence deps I, ∀ σ ∈ deps, HoldsIn σ s.result) ∧
    ∀ s : InfiniteChaseSequence deps I, ∀ σ ∈ deps, HoldsIn σ s.result :=
  ⟨fun s _ hσ => s.holdsIn_result hσ, fun s _ hσ => s.holdsIn_result hσ⟩

end Cslib.Databases.INDChase
