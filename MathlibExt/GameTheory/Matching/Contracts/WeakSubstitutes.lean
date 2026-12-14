/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.Matching.Contracts.Choice

/-!
# Unilateral and bilateral substitutes for matching with contracts

Two weakenings of the substitutes condition on one hospital's choice function over contracts,
each asking that a rejected contract stay rejected when the menu grows, but only for menus in
which the doctors of the contracts involved do not already appear.

Contracts are the elements of `X`, each naming a doctor through `d : X → D`, and the hospital
chooses by a `ChoiceFn X`. Substitutes is `ChoiceFn.Substitutes` of
`MathlibExt.GameTheory.Matching.Contracts`, which asks the same of every menu.

Substitutes implies unilateral substitutes implies bilateral substitutes
(`unilateralSubstitutes_of_substitutes`, `bilateralSubstitutes_of_unilateralSubstitutes`), and
neither implication reverses (`exists_bilateralSubstitutes_not_unilateralSubstitutes`,
`exists_unilateralSubstitutes_not_substitutes`), as the source's own examples show.

## References

* J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
  Journal of Economic Theory 145(5):1704–1723, 2010, Definitions 2, 3 and 5 and Examples 1
  and 3, https://doi.org/10.1016/j.jet.2010.01.007.
* J. W. Hatfield and P. R. Milgrom, *Matching with contracts*, American Economic Review
  95(4):913–935, 2005, Section II, https://doi.org/10.1257/0002828054825466.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.Contracts

open Finset

variable {X D : Type*} [DecidableEq X] [DecidableEq D]

/-- **Unilateral substitutes.** A contract `z` whose doctor appears in no contract of the menu
`Y` and which is rejected from `Y ∪ {z}` is rejected from `Y ∪ {x, z}` as well, whatever the
added contract `x`.

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, Definition 5,
https://doi.org/10.1016/j.jet.2010.01.007. -/
def UnilateralSubstitutes (d : X → D) (C : ChoiceFn X) : Prop :=
  ∀ (Y : Finset X) (x z : X), d z ∉ Y.image d →
    z ∉ C.choose (insert z Y) → z ∉ C.choose (insert x (insert z Y))

/-- **Bilateral substitutes.** The same, asked only when neither the doctor of the rejected
contract `z` nor the doctor of the added contract `x` appears in a contract of the menu `Y`.

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, Definition 3,
https://doi.org/10.1016/j.jet.2010.01.007. -/
def BilateralSubstitutes (d : X → D) (C : ChoiceFn X) : Prop :=
  ∀ (Y : Finset X) (x z : X), d x ∉ Y.image d → d z ∉ Y.image d →
    z ∉ C.choose (insert z Y) → z ∉ C.choose (insert x (insert z Y))

/-- Substitutes implies unilateral substitutes: substitutes asks the same of every menu, with
no condition on the doctors.

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, the remark after Definition 5 that
substitutes implies unilateral substitutes, https://doi.org/10.1016/j.jet.2010.01.007. -/
theorem unilateralSubstitutes_of_substitutes (d : X → D) {C : ChoiceFn X}
    (h : C.Substitutes) : UnilateralSubstitutes d C := by
  intro Y x z _ hz hmem
  exact hz (h _ _ (subset_insert _ _) (mem_inter.2 ⟨hmem, mem_insert_self _ _⟩))

/-- Unilateral substitutes implies bilateral substitutes: bilateral substitutes asks the same
of fewer menus.

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, the remark after Definition 5 that
unilateral substitutes implies bilateral substitutes,
https://doi.org/10.1016/j.jet.2010.01.007. -/
theorem bilateralSubstitutes_of_unilateralSubstitutes {d : X → D} {C : ChoiceFn X}
    (h : UnilateralSubstitutes d C) : BilateralSubstitutes d C :=
  fun Y x z _ hz => h Y x z hz

/-! ### The source's examples, which separate the three conditions

Four contracts of two doctors: `0` and `1` are the contracts of the first doctor, `2` and `3`
those of the second. A hospital choosing by a strict ranking of bundles is `ChoiceFn.ofRanked`,
which takes the first bundle of the ranking that the menu contains. -/

/-- The doctor of each of the four contracts: the first doctor holds `0` and `1`, the second
`2` and `3`.

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, Examples 1 and 3, whose contracts `x, x'`
belong to one doctor and `z, z'` to another, https://doi.org/10.1016/j.jet.2010.01.007. -/
def exampleDoctor : Fin 4 → Fin 2 := fun i => if i.val < 2 then 0 else 1

/-- **Two specialists, or one generalist.** The hospital prefers filling its two specialist
positions, `1` and `3`, to the generalist contracts `0` and `2`, and the ranking is
`{1, 3} ≻ {0} ≻ {2} ≻ {1} ≻ {3}`.

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, Example 1, the preferences under which two
specialists are preferred to one generalist, https://doi.org/10.1016/j.jet.2010.01.007. -/
def specialistPairChoice : ChoiceFn (Fin 4) :=
  ChoiceFn.ofRanked [{1, 3}, {0}, {2}, {1}, {3}]

/-- **One doctor in each specialty.** The hospital has two positions in different specialties,
prefers one doctor in each, and ranks
`{1, 2} ≻ {0, 3} ≻ {0, 2} ≻ {1, 3} ≻ {1} ≻ {0} ≻ {3} ≻ {2}`.

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, Example 3, the preferences of a hospital
with one position in each of two specialties, https://doi.org/10.1016/j.jet.2010.01.007. -/
def crossSpecialtyChoice : ChoiceFn (Fin 4) :=
  ChoiceFn.ofRanked [{1, 2}, {0, 3}, {0, 2}, {1, 3}, {1}, {0}, {3}, {2}]

/-- Bilateral substitutes does not imply unilateral substitutes: the hospital that prefers two
specialists to one generalist satisfies the first and not the second.

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, Example 1,
https://doi.org/10.1016/j.jet.2010.01.007. -/
theorem exists_bilateralSubstitutes_not_unilateralSubstitutes :
    ∃ (d : Fin 4 → Fin 2) (C : ChoiceFn (Fin 4)),
      BilateralSubstitutes d C ∧ ¬ UnilateralSubstitutes d C :=
  ⟨exampleDoctor, specialistPairChoice, by unfold BilateralSubstitutes; decide,
    by unfold UnilateralSubstitutes; decide⟩

/-- Unilateral substitutes does not imply substitutes: the hospital with one position in each
of two specialties satisfies the first and not the second.

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, Example 3,
https://doi.org/10.1016/j.jet.2010.01.007. -/
theorem exists_unilateralSubstitutes_not_substitutes :
    ∃ (d : Fin 4 → Fin 2) (C : ChoiceFn (Fin 4)),
      UnilateralSubstitutes d C ∧ ¬ C.Substitutes :=
  ⟨exampleDoctor, crossSpecialtyChoice, by unfold UnilateralSubstitutes; decide,
    by unfold ChoiceFn.Substitutes; decide⟩

end MathlibExt.GameTheory.Matching.Contracts
