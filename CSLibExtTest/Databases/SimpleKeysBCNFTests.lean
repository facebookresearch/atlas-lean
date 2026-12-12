/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.NormalForms

/-!
# Tests for third normal form with simple keys

Attributes `0, 1, 2`, scheme `{0, 1, 2}`.
* With `{0} → {1, 2}` and `{1} → {0}` the keys are `{0}` and `{1}`, the scheme is in third normal
  form, and the theorem gives Boyce–Codd normal form.
* Both hypotheses are needed. The Lectures schema of Abiteboul, Hull and Vianu
  (Examples 11.2.10 and 11.2.12), `C → P` and `PH → C` with `C, P, H = 0, 1, 2`, is in third
  normal form but not in BCNF; its key `{1, 2}` is not simple. With `{0} → {1}` and `{1} → {2}`
  the only key is `{0}`, but the scheme is not in third normal form and not in BCNF.
-/

@[expose] public section

namespace Cslib.Databases.SimpleKeysBCNFTests

open Cslib.Databases

-- Statement pin.
example {A : Type*} [DecidableEq A] {F : Finset (FD A)} {S : Finset A} (h3 : Is3NF F S)
    (hkeys : ∀ K, IsSchemeKey F S K → K.card = 1) : IsBCNF F S :=
  isBCNF_of_is3NF_of_forall_card_eq_one h3 hkeys

/-- Keys of `S` lie in `S`, so it suffices to check the subsets of `S`. -/
private theorem forall_key_of_powerset {F : Finset (FD (Fin 3))} {S : Finset (Fin 3)}
    (h : ∀ K ∈ S.powerset, IsSchemeKey F S K → K.card = 1) :
    ∀ K, IsSchemeKey F S K → K.card = 1 :=
  fun K hK => h K (Finset.mem_powerset.mpr hK.1) hK

/-- `{0} → {1, 2}` and `{1} → {0}`. -/
private def twoKeys : Finset (FD (Fin 3)) := {⟨{0}, {1, 2}⟩, ⟨{1}, {0}⟩}

-- All keys of `{0, 1, 2}` are single attributes, the scheme is in third normal form, and the
-- theorem gives BCNF.
example : IsBCNF twoKeys Finset.univ :=
  isBCNF_of_is3NF_of_forall_card_eq_one (by unfold twoKeys; decide)
    (forall_key_of_powerset (by unfold twoKeys; decide))

/-- Lectures: `C → P` and `PH → C` with `C, P, H = 0, 1, 2`. -/
private def lectures : Finset (FD (Fin 3)) := {⟨{0}, {1}⟩, ⟨{1, 2}, {0}⟩}

-- Third normal form alone does not suffice: Lectures is in third normal form, not in BCNF, and
-- its key `{1, 2}` is not simple.
example : Is3NF lectures Finset.univ ∧ ¬ IsBCNF lectures Finset.univ ∧
    IsSchemeKey lectures Finset.univ {1, 2} := by
  unfold lectures
  decide

/-- `{0} → {1}` and `{1} → {2}`. -/
private def chain : Finset (FD (Fin 3)) := {⟨{0}, {1}⟩, ⟨{1}, {2}⟩}

-- Simple keys alone do not suffice: the only key is `{0}`, but the scheme is neither in third
-- normal form nor in BCNF.
example : (∀ K ∈ (Finset.univ : Finset (Fin 3)).powerset,
      IsSchemeKey chain Finset.univ K → K.card = 1) ∧
    ¬ Is3NF chain Finset.univ ∧ ¬ IsBCNF chain Finset.univ := by
  unfold chain
  decide

end Cslib.Databases.SimpleKeysBCNFTests
