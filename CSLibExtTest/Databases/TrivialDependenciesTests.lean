/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.TrivialDependencies

/-!
# Tests for tautological dependencies

Statement pins. Over the attributes `0, 1, 2` with natural-number values, the multivalued
dependency `{0} ↠ {1}` is not a tautology, and it fails in the two-tuple relation
`{(0, 0, 0), (0, 1, 1)}`; the trivial `{0} ↠ {0}` is one. With values in `Unit` every
multivalued dependency holds in every relation over `U`, so the hypothesis of two distinct values
is needed.
-/

@[expose] public section

namespace Cslib.Databases.TrivialDependenciesTests

open Cslib.Databases

-- Statement pins.
example {A : Type*} {f : FD A} :
    (∀ (V : Type) (r : Set (A → V)), f.HoldsIn r) ↔ f.rhs ⊆ f.lhs :=
  FD.holdsIn_all_iff

example {A D : Type*} [Fintype A] [DecidableEq A] [DecidableEq D] {U X Y : Finset A}
    (hX : X ⊆ U) (hY : Y ⊆ U) {d₀ d₁ : D} (hd : d₀ ≠ d₁) :
    (∀ r : Finset (Tuple A D), IsOver U r → MVD.HoldsIn U ⟨X, Y⟩ r) ↔
      Y ⊆ X ∨ X ∪ Y = U :=
  MVD.holdsIn_all_iff hX hY hd

-- `{0} ↠ {1}` over `{0, 1, 2}` is not a tautology.
example : ¬ ∀ r : Finset (Tuple (Fin 3) ℕ), IsOver Finset.univ r →
    MVD.HoldsIn Finset.univ ⟨{0}, {1}⟩ r := by
  rw [MVD.holdsIn_all_iff (Finset.subset_univ _) (Finset.subset_univ _) (by decide : 0 ≠ 1)]
  decide

/-- The relation `{(0, 0, 0), (0, 1, 1)}`. -/
def r₀ : Finset (Tuple (Fin 3) ℕ) := {fun _ => some 0, fun i => if i = 0 then some 0 else some 1}

-- It violates `{0} ↠ {1}`: the exchanged tuple `(0, 0, 1)` is missing.
example : ¬ MVD.HoldsIn Finset.univ ⟨{0}, {1}⟩ r₀ := by
  decide

-- `{0} ↠ {0}` is a tautology.
example (r : Finset (Tuple (Fin 3) ℕ)) (hr : IsOver Finset.univ r) :
    MVD.HoldsIn Finset.univ ⟨{0}, {0}⟩ r :=
  (MVD.holdsIn_all_iff (Finset.subset_univ _) (Finset.subset_univ _) (by decide : 0 ≠ 1)).mpr
    (Or.inl subset_rfl) r hr

-- With values in `Unit`, every multivalued dependency holds in every relation over `U`.
example (U X Y : Finset (Fin 3)) (hX : X ⊆ U) (hY : Y ⊆ U)
    (r : Finset (Tuple (Fin 3) Unit)) (hr : IsOver U r) : MVD.HoldsIn U ⟨X, Y⟩ r := by
  rw [MVD.holdsIn_iff_exchange hr hX hY]
  intro t ht u hu _
  have htu : t = u := funext fun a => by
    have h₁ := hr t ht a
    have h₂ := hr u hu a
    cases htc : t a <;> cases huc : u a <;> simp_all
  exact ⟨t, ht, fun _ _ => rfl, fun a _ => congrFun htu a⟩

end Cslib.Databases.TrivialDependenciesTests
