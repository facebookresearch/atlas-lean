/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FunctionalDependencies

/-!
# Tests for derivability with reflexivity and pseudotransitivity

Statement pin for `derivesRP_iff_derives`. Attributes `A, …, F` are `0, …, 5`, with the
dependencies `AB → C`, `A → D` and `CD → EF` of Abiteboul, Hull and Vianu, Exercise 8.8.
* `AB → F` is derivable with reflexivity and pseudotransitivity alone; `A → C` is not.
* Augmentation, which is not a rule here, is obtained directly from the two rules.
-/

@[expose] public section

namespace Cslib.Databases.DerivesRPTests

open Cslib.Databases

-- Statement pin.
example {A : Type*} [DecidableEq A] {F : Finset (FD A)} {f : FD A} :
    DerivesRP F f ↔ Derives F f :=
  derivesRP_iff_derives

/-- The dependencies of Abiteboul, Hull and Vianu, Exercise 8.8, over `A, …, F = 0, …, 5`:
`AB → C`, `A → D`, `CD → EF`. -/
private def ex88 : Finset (FD (Fin 6)) := {⟨{0, 1}, {2}⟩, ⟨{0}, {3}⟩, ⟨{2, 3}, {4, 5}⟩}

-- `AB → F` is derivable with reflexivity and pseudotransitivity alone (through the equivalence
-- and the closure decision procedure).
example : DerivesRP ex88 ⟨{0, 1}, {5}⟩ :=
  derivesRP_iff_derives.mpr (by unfold ex88; decide)

-- `A → C` is not derivable: the closure of `A` is `AD`.
example : ¬ DerivesRP ex88 ⟨{0}, {2}⟩ := fun h => by
  have h' := derivesRP_iff_derives.mp h
  revert h'
  unfold ex88
  decide

-- Augmentation is not a rule here but is obtained directly: from `A → D`, `A ∪ B → D ∪ B`.
example : DerivesRP ex88 ⟨{0} ∪ {1}, {3} ∪ {1}⟩ :=
  .pseudotrans (.mem (by unfold ex88; decide)) (.refl subset_rfl)

end Cslib.Databases.DerivesRPTests
