/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.SubdirectlyIrreducible

/-! # Tests for subdirect irreducibility -/

namespace MathlibExtTest.ModelTheory.SubdirectlyIrreducible

open FirstOrder Language

attribute [local instance] Language.emptyStructure

private instance (A : Type) [Nonempty A] : IsFiniteTypeAlgebra Language.empty A where
  isAlgebraic _ := inferInstanceAs (IsEmpty Empty)
  finite_functions := Finite.of_injective (β := Empty) (fun s => s.2) fun s => s.2.elim
  nonempty := inferInstance

example : ¬ Language.empty.IsSubdirectlyIrreducible Unit :=
  not_isSubdirectlyIrreducible_of_subsingleton _ _

/-- On two elements, any congruence other than equality is the universal relation. -/
public theorem bool_isSubdirectlyIrreducible (L : Language) [L.Structure Bool]
    [L.IsFiniteTypeAlgebra Bool] : L.IsSubdirectlyIrreducible Bool := by
  refine ⟨fun _ _ => True, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact ⟨IsEquiv.of_equivalence ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩,
      fun _ _ _ _ => trivial⟩
  · intro h
    have he : false = true := Eq.mp (congrFun (congrFun h false) true) trivial
    exact Bool.noConfusion he
  · rintro r ⟨hr, hne⟩
    have hft : r false true := by
      by_contra hft
      apply hne
      funext x y
      apply propext
      constructor
      · intro h
        cases x <;> cases y
        · rfl
        · exact False.elim (hft h)
        · exact False.elim (hft (hr.isEquiv.symm true false h))
        · rfl
      · intro h
        subst y
        exact hr.isEquiv.refl x
    intro x y _
    cases x <;> cases y
    · exact hr.isEquiv.refl false
    · exact hft
    · exact hr.isEquiv.symm false true hft
    · exact hr.isEquiv.refl true

-- The empty-language algebra on three points has nonidentity congruences, but no least one.
example : ¬ Language.empty.IsSubdirectlyIrreducible (Fin 3) := by
  let r₀ : Fin 3 → Fin 3 → Prop := fun x y => (x == 0) = (y == 0)
  let r₁ : Fin 3 → Fin 3 → Prop := fun x y => (x == 1) = (y == 1)
  have congruence (f : Fin 3 → Bool) :
      Language.empty.IsAlgebraCongruence (Fin 3) (fun x y => f x = f y) :=
    ⟨IsEquiv.of_equivalence ⟨fun _ => rfl, Eq.symm, Eq.trans⟩,
      fun op => isEmptyElim op⟩
  have h₀ : r₀ ≠ Eq := by
    intro h
    have hp : r₀ 1 2 := by decide
    have he : (1 : Fin 3) = 2 := Eq.mp (congrFun (congrFun h 1) 2) hp
    exact (by decide : (1 : Fin 3) ≠ 2) he
  have h₁ : r₁ ≠ Eq := by
    intro h
    have hp : r₁ 0 2 := by decide
    have he : (0 : Fin 3) = 2 := Eq.mp (congrFun (congrFun h 0) 2) hp
    exact (by decide : (0 : Fin 3) ≠ 2) he
  have hsep : ∀ x y : Fin 3, r₀ x y → r₁ x y → x = y := by decide
  rintro ⟨r, ⟨⟨hr, hne⟩, hleast⟩⟩
  have le₀ : r ≤ r₀ := hleast ⟨congruence _, h₀⟩
  have le₁ : r ≤ r₁ := hleast ⟨congruence _, h₁⟩
  apply hne
  funext x y
  exact propext ⟨fun h => hsep x y (le₀ x y h) (le₁ x y h),
    fun h => h ▸ hr.isEquiv.refl x⟩

end MathlibExtTest.ModelTheory.SubdirectlyIrreducible
