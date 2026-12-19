/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.Datalog.Fixpoint

/-!
# The immediate consequence operator is monotone

The operator `T_P` of a Datalog program keeps the facts of its argument over relations that head
no rule and adds the heads of all rule instances whose bodies hold in the argument. Both parts grow
with the argument, so `T_P` is monotone, and so is the operator `T_{P,I}` sending `J` to the heads
of rule instances whose bodies hold in `I ∪ J`. On a union `I ∪ J` of facts over relations that
head no rule and facts over relations that head a rule, `T_P(I ∪ J) = I ∪ T_{P,I}(J)`.

Source: S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995;
authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Section 12.3,
Lemma 12.3.1(i) (p. 283).
-/

@[expose] public section

namespace Cslib.Databases.Datalog

/-- **The immediate consequence operator is monotone.** For a Datalog program `P`,

1. the operator `T_P` (`Program.T`) is monotone: `K ⊆ K'` implies `T_P(K) ⊆ T_P(K')`;
2. for every set of facts `I`, the operator `T_{P,I}` sending `J` to the heads of the rule
   instances of `P` whose bodies hold in `I ∪ J` (`P.conseq (I ∪ J)`) is monotone; and
3. if no relation of a fact of `I` heads a rule of `P` and every relation of a fact of `J` heads
   one, then `T_P(I ∪ J) = I ∪ T_{P,I}(J)`.

Source: S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995;
authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Section 12.3,
Lemma 12.3.1(i) (p. 283). -/
theorem Program.T_monotone (P : Program) :
    Monotone P.T ∧ (∀ I : Set Fact, Monotone fun J => P.conseq (I ∪ J)) ∧
      ∀ I J : Set Fact, (∀ f ∈ I, ¬ P.IsIDB f.1) → (∀ f ∈ J, P.IsIDB f.1) →
        P.T (I ∪ J) = I ∪ P.conseq (I ∪ J) := by
  refine ⟨P.T.monotone, fun I _ _ h => P.conseq_mono (Set.union_subset_union_right I h),
    fun I J hI hJ => ?_⟩
  ext f
  change f ∈ {f | f ∈ I ∪ J ∧ ¬ P.IsIDB f.1} ∪ P.conseq (I ∪ J) ↔ _
  constructor
  · rintro (⟨hf | hf, hn⟩ | hf)
    · exact Or.inl hf
    · exact absurd (hJ f hf) hn
    · exact Or.inr hf
  · rintro (hf | hf)
    · exact Or.inl ⟨Or.inl hf, hI f hf⟩
    · exact Or.inr hf

end Cslib.Databases.Datalog
