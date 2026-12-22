/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.FDPropositionalEntailment

/-! # Boolean semantics of functional dependencies -/

namespace Cslib.Databases.FDPropositionalEntailmentTests

example {A : Type*} (F : Finset (FD A)) (f : FD A) :
    Entails F f ↔ ∀ v : A → Bool, (∀ g ∈ F, g.TruthHolds v) → f.TruthHolds v :=
  entails_iff_forall_truthHolds F f

example {A : Type*} (f : FD A) (v : A → Bool) :
    f.HoldsIn ({(fun _ => true), v} : Set (A → Bool)) ↔ f.TruthHolds v :=
  f.holdsIn_booleanPair_iff v

-- A two-row Boolean relation satisfies B → A but not A → B.
example : ¬ Entails ({⟨{1}, {0}⟩} : Finset (FD (Fin 2))) ⟨{0}, {1}⟩ := by
  intro h
  let v : Fin 2 → Bool := fun i => decide (i = 0)
  have hv (g : FD (Fin 2)) (hg : g ∈ ({⟨{1}, {0}⟩} : Finset (FD (Fin 2)))) :
      g.TruthHolds v := by
    have he : g = ⟨{1}, {0}⟩ := Finset.mem_singleton.mp hg
    subst g
    intro hleft
    exact ((by decide : v 1 ≠ true) (hleft 1 (Finset.mem_singleton.mpr rfl))).elim
  have hf := (entails_iff_forall_truthHolds _ _).mp h v hv
  have hh : ∀ i ∈ ({0} : Finset (Fin 2)), v i = true := by
    intro i hi
    have he : i = 0 := Finset.mem_singleton.mp hi
    subst i
    rfl
  exact (by decide : v 1 ≠ true) (hf hh 1 (Finset.mem_singleton.mpr rfl))

end Cslib.Databases.FDPropositionalEntailmentTests
