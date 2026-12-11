/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.Foundations.PartialBooleanAlgebra

namespace MathlibExt.QuantumInformation.PartialBooleanAlgebra

/-- `⊤` is strongly satisfied in every partial Boolean structure. -/
example {A : Type} (P : PartialBooleanStructure A) : P.StronglySatisfies .top :=
  ⟨fun _ => P.one, rfl⟩

/-- A variable is weakly satisfied wherever `1 ≠ 0`, by assigning it `1`. -/
example {A : Type} (P : PartialBooleanStructure A) (h : P.one ≠ P.zero) :
    P.WeaklySatisfies (.var 0) :=
  ⟨fun _ => P.one, P.one, rfl, h⟩

/-- `¬⊤` is not weakly satisfied in a projector algebra: its value `I - I` is `0`. -/
example (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    ¬ (projectorStructure ℝ H).WeaklySatisfies (.neg .top) := by
  rintro ⟨α, a, h, ha⟩
  simp only [PartialBooleanStructure.eval, Option.map_some, Option.some.injEq] at h
  apply ha
  rw [← h]
  exact Subtype.ext (sub_self _)

/-- Commuting projectors are commeasurable; in particular every projector is commeasurable
with itself. -/
example (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Projector ℂ H) : (projectorStructure ℂ H).commeas E E :=
  rfl

/-- The projector algebra of `ℝ¹` belongs to the finite-dimensional class. -/
example : (⟨_, projectorStructure ℝ (EuclideanSpace ℝ (Fin 1))⟩ :
    Σ A : Type, PartialBooleanStructure A) ∈ projectorClassFinDim ℝ :=
  ⟨1, le_rfl, rfl⟩

/-- The two-element structure on `Bool` in which every pair is commeasurable. -/
private def boolStructure : PartialBooleanStructure Bool where
  zero := false
  one := true
  commeas _ _ := True
  neg := not
  join a b _ := a || b
  meet a b _ := a && b

/-- Non-vacuity: the two-element total structure is a partial Boolean algebra, with `Bool`
itself as the Boolean algebra extending every set of elements. -/
example : boolStructure.IsPartialBooleanAlgebra := by
  refine ⟨fun _ => trivial, fun _ _ _ => trivial, fun S _ =>
    ⟨Set.univ, Set.subset_univ S, trivial, trivial, fun _ _ _ _ _ => trivial, ?_⟩⟩
  refine ⟨(Equiv.Set.univ Bool).booleanAlgebra, rfl, rfl, fun _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩

/-- The identity is a morphism of every partial Boolean structure. -/
example {A : Type} (P : PartialBooleanStructure A) : P.IsHom P id where
  map_commeas h := h
  map_zero := rfl
  map_one := rfl
  map_neg _ := rfl
  map_join _ _ _ := rfl
  map_meet _ _ _ := rfl

end MathlibExt.QuantumInformation.PartialBooleanAlgebra
