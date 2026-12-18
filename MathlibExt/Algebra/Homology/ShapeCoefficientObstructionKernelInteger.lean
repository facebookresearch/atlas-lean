/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.ShapeCoefficientObstructionKernel
public import MathlibExt.Algebra.Homology.NoEdgeCoefficientObstructions

/-!
# Loss of coefficient detection at an omitted vertex

The map from the no-edge Unit shape to the no-edge Bool shape selecting false
misses a genuine integer identity coefficient at true. Its pullback is zero,
although the original transformation is outside the coefficient obstruction kernel.
-/

@[expose] public noncomputable section

open HomologicalComplex

namespace CategoryTheory.NatTrans

/-- An actual integer coefficient family supported on the omitted Boolean vertex.

Let C = ModuleCat.{0} ℤ and U = 𝟭 C. On the no-edge Bool shape, the family
a : Bool → (U ⟶ U) has a_false = 0 and a_true = 𝟙 U. The identity coefficient
acts on the rank-one integer module by 1 ↦ 1.

Hypotheses: the concrete displayed module category and the no-edge shape.
Source: explicit zero and identity natural transformations.
-/
def omittedBooleanCoefficientFamily :
    Bool → ((𝟭 (ModuleCat.{0} ℤ)) ⟶ 𝟭 (ModuleCat.{0} ℤ))
  | false => 0
  | true => 𝟙 _

/-- The actual mapped-complex transformation with a coefficient at the omitted vertex.

With C,U,a as above and c_B = ComplexShape.noEdgeCoefficientShape Bool, this
constructs ξ : U.mapHomologicalComplex c_B ⟶ U.mapHomologicalComplex c_B from a.
All edge-compatibility obligations are discharged by the actual absence of edges.

Hypotheses: the concrete no-edge Bool shape, with no fullness assumption.
Source: mapHomologicalComplexFamily applied to the explicit coefficient family.
-/
def omittedBooleanCoefficient :
    (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex
        (ComplexShape.noEdgeCoefficientShape Bool) ⟶
      (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex
        (ComplexShape.noEdgeCoefficientShape Bool) :=
  mapHomologicalComplexFamily (ComplexShape.noEdgeCoefficientShape Bool)
    omittedBooleanCoefficientFamily (fun _ _ h => False.elim h)

/-- Selecting the false vertex gives the zero transformation on integer complexes.

Let c_U and c_B be the no-edge Unit and Bool shapes, and let f : Unit → Bool
be the actual function f(_) = false. For the concrete ξ above, the typed result is
pullbackShapeCoefficient c_U c_B f hf ξ = 0 : H_U^{c_U} ⟶ H_U^{c_U}.

Hypotheses: hf is the actual vacuous edge-preservation proof; f is not surjective.
Source: the zero false-vertex coefficient and the actual pullback family definition.
-/
theorem omittedBooleanCoefficient_pullback_zero :
    pullbackShapeCoefficient (ComplexShape.noEdgeCoefficientShape Unit)
        (ComplexShape.noEdgeCoefficientShape Bool) (fun _ : Unit => false)
        (fun _ _ h => False.elim h) omittedBooleanCoefficient = 0 := by
  apply NatTrans.ext
  funext K
  apply HomologicalComplex.hom_ext
  intro i
  cases i
  rfl

/-- The original integer transformation is outside the coefficient obstruction kernel.

In the concrete C,U,c_B,ξ context above, the typed conclusion is ξ ∉ K_{c_B}.
Its true-vertex coefficient is the identity of U; on the rank-one integer module
this sends 1 to 1, whereas a zero coefficient sends 1 to 0.

Hypotheses: the actual no-edge Bool shape and integer module, without a nonzero axiom.
Source: the family component reader and evaluation of actual integer morphisms.
-/
theorem omittedBooleanCoefficient_not_mem :
    omittedBooleanCoefficient ∉ shapeCoefficientObstructionSubgroup
      (F := 𝟭 (ModuleCat.{0} ℤ)) (G := 𝟭 (ModuleCat.{0} ℤ))
      (ComplexShape.noEdgeCoefficientShape Bool) := by
  intro h
  have hc := (shapeCoefficientObstruction_mem_iff
    (ComplexShape.noEdgeCoefficientShape Bool) omittedBooleanCoefficient).mp h true
  have he : shapeCoefficient (ComplexShape.noEdgeCoefficientShape Bool)
      omittedBooleanCoefficient true = 𝟙 (𝟭 (ModuleCat.{0} ℤ)) := by
    exact shapeCoefficient_mapHomologicalComplexFamily
      (ComplexShape.noEdgeCoefficientShape Bool) omittedBooleanCoefficientFamily
      (fun _ _ h => False.elim h) true
  have hid : (𝟙 (𝟭 (ModuleCat.{0} ℤ)) :
      (𝟭 (ModuleCat.{0} ℤ)) ⟶ 𝟭 (ModuleCat.{0} ℤ)) = 0 := he.symm.trans hc
  have hm := congrArg (fun ν : (𝟭 (ModuleCat.{0} ℤ)) ⟶
    𝟭 (ModuleCat.{0} ℤ) => ν.app (ModuleCat.of ℤ ℤ)) hid
  have hOne := congrArg
    (fun v : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => v (1 : ℤ)) hm
  change (1 : ℤ) = 0 at hOne
  exact one_ne_zero hOne

/-- The actual Unit-to-Bool vertex function misses the true vertex.

For the same f : Unit → Bool, f(_) = false, the result is
¬ Function.Surjective f. A preimage of true would assert false = true.

Hypotheses: the concrete two shapes and the displayed function only.
Source: Boolean constructor discrimination.
-/
theorem omittedBooleanVertex_not_surjective :
    ¬ Function.Surjective (fun _ : Unit => false) := by
  intro h
  rcases h true with ⟨i, hi⟩
  cases hi

/-- A genuine failure of coefficient-kernel reflection for a nonsurjective shape change.

For the concrete integer ξ and f above, its actual coefficient pullback belongs
to K_{c_U}, while ξ ∉ K_{c_B}. Thus the surjective-vertex hypothesis of the
general reflection theorem cannot be removed for arbitrary edge-preserving maps.

Hypotheses: the concrete no-edge Unit and Bool shapes and integer identity reader.
Source: the actual zero pullback and the rank-one identity coefficient calculation.
-/
theorem omittedBooleanCoefficient_kernel_loss :
    (pullbackShapeCoefficient (ComplexShape.noEdgeCoefficientShape Unit)
        (ComplexShape.noEdgeCoefficientShape Bool) (fun _ : Unit => false)
        (fun _ _ h => False.elim h) omittedBooleanCoefficient ∈
      shapeCoefficientObstructionSubgroup
        (F := 𝟭 (ModuleCat.{0} ℤ)) (G := 𝟭 (ModuleCat.{0} ℤ))
        (ComplexShape.noEdgeCoefficientShape Unit)) ∧
      omittedBooleanCoefficient ∉ shapeCoefficientObstructionSubgroup
        (F := 𝟭 (ModuleCat.{0} ℤ)) (G := 𝟭 (ModuleCat.{0} ℤ))
        (ComplexShape.noEdgeCoefficientShape Bool) := by
  constructor
  · rw [omittedBooleanCoefficient_pullback_zero]
    exact (shapeCoefficientObstructionSubgroup _).zero_mem
  · exact omittedBooleanCoefficient_not_mem

end CategoryTheory.NatTrans
