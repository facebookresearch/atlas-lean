/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FunctionalDependencyChase

/-!
# The result of the chase for functional dependencies satisfies them

A successful chase sequence ends at an atom set where no step applies, and no step applies
exactly when every functional dependency holds (`FDChase.no_step_iff`). So the final atom set
of every successful sequence, and the unique chase result when it is not failure, satisfy the
dependencies, with variables read as values.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>, Lemma 10.8 (p. 73).
-/

@[expose] public section

namespace Cslib.Databases.FDChase

variable {S : RelationalSchema} {C V : Type*} [LinearOrder V]
  {deps : (R : S.Name) → Set (FD (S.Attr R))} {I : AtomSet S C V}

/-- **The result of the chase for functional dependencies satisfies them.** Let `I` be a finite
atom set and `deps` a set of functional dependencies on its schema. The final atom set `J` of
every successful chase sequence from `I` satisfies every dependency of `deps` on the extent of
its relation, with variables read as values. In particular, when the chase from `I` has a
unique outcome (`result`) and that outcome is an atom set `J` rather than failure, `J`
satisfies every dependency.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>, Lemma 10.8 (p. 73). -/
theorem holdsIn_of_successful :
    (∀ (s : Sequence deps I) (J : AtomSet S C V), s.outcome = some J →
      ∀ R, ∀ f ∈ deps R, f.HoldsIn (J.val R)) ∧
    ∀ (h : ∃! outcome, ∃ s : Sequence deps I, s.outcome = outcome) (J : AtomSet S C V),
      result h = some J → ∀ R, ∀ f ∈ deps R, f.HoldsIn (J.val R) := by
  have hseq : ∀ (s : Sequence deps I) (J : AtomSet S C V), s.outcome = some J →
      ∀ R, ∀ f ∈ deps R, f.HoldsIn (J.val R) := fun s J hJ =>
    (no_step_iff deps J).1 (s.saturated J hJ)
  refine ⟨hseq, fun h J hJ => ?_⟩
  obtain ⟨_, s, -⟩ := h.exists
  exact hseq s J ((result_eq_outcome h s).symm.trans hJ)

end Cslib.Databases.FDChase
