/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import MathlibExt.AlgebraicTopology.ModelCategory.OriginalGeneratedModel
public import Mathlib.CategoryTheory.SmallObject.Basic

/-!
# Kan recognition for caller-selected model classes

Use Mathlib's small-object factorization records in `OriginalGeneratedModel.recognition`.
The caller can then construct a model category with its existing cofibration, fibration,
and weak-equivalence instances when those classes equal `I.rlp.llp`, `J.rlp`, and `W`.

This is the two-family recognition theorem of Kan, as stated in Hovey, *Model Categories*,
Theorem 2.1.19. The hypothesis `I.rlp = J.rlp ⊓ W` combines condition 5 and the
right-class alternative of condition 6; the canonical recognition result uses the given
`J` factorization to
prove `J.rlp.llp = I.rlp.llp ⊓ W`. No accessibility hypothesis or global model instance
is introduced.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra.GeneratedRecognition

variable {C : Type u} [Category.{v} C]

/-- For families `I` and `J` admitting the small-object argument, assume that `W` has
 two-out-of-three, `I.rlp = J.rlp ⊓ W`, and `J.rlp.llp ≤ W`. The resulting recognition data
have family `J`, Mathlib's functorial factorizations for `I` and `J`, and the equations
`J.rlp.llp = I.rlp.llp ⊓ W` and `J.rlp ⊓ W = I.rlp`. -/
def ofGenerators (I J W : MorphismProperty C)
    [I.HasSmallObjectArgument.{w}] [J.HasSmallObjectArgument.{w}]
    (weak_two_out_of_three : W.HasTwoOutOfThreeProperty)
    (trivialFibrations_eq : I.rlp = J.rlp ⊓ W)
    (trivialCofibrations_weak : J.rlp.llp ≤ W) :
    OriginalGeneratedModel.RecognitionData I W :=
  OriginalGeneratedModel.recognition I J W weak_two_out_of_three trivialFibrations_eq
    trivialCofibrations_weak (functorialFactorizationData I.rlp.llp I.rlp)
    (functorialFactorizationData J.rlp.llp J.rlp)

/-- Given recognition data `d` for `I` and `W`, two-out-of-three for `W`, and finite limits
and colimits, construct the model category on the caller's existing classes. The cofibrations,
fibrations and weak equivalences must equal `I.rlp.llp`, `d.J.rlp` and `W`; the two weak
factorization systems have trivial-right and trivial-left classes `I.rlp` and `d.J.rlp.llp`. -/
@[instance_reducible]
def modelCategoryOnClasses {I W : MorphismProperty C}
    (d : OriginalGeneratedModel.RecognitionData I W)
    [CategoryWithCofibrations C] [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [HasFiniteLimits C] [HasFiniteColimits C]
    (weak_two_out_of_three : W.HasTwoOutOfThreeProperty)
    (cofibrations_eq : cofibrations C = I.rlp.llp)
    (fibrations_eq : fibrations C = d.J.rlp)
    (weakEquivalences_eq : weakEquivalences C = W) :
    ModelCategory C := by
  have hTC : trivialCofibrations C = d.J.rlp.llp := by
    change cofibrations C ⊓ weakEquivalences C = d.J.rlp.llp
    rw [cofibrations_eq, weakEquivalences_eq, ← d.trivialCofibrations_eq]
  have hTF : trivialFibrations C = I.rlp := by
    change fibrations C ⊓ weakEquivalences C = I.rlp
    rw [fibrations_eq, weakEquivalences_eq, d.trivialFibrations_eq]
  let : (weakEquivalences C).HasTwoOutOfThreeProperty := by
    rw [weakEquivalences_eq]
    exact weak_two_out_of_three
  let : IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C) := by
    rw [cofibrations_eq, hTF]
    exact d.cofibration_wfs
  let : IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C) := by
    rw [hTC, fibrations_eq]
    exact d.trivialCofibration_wfs
  exact ModelCategory.mk' C

end HomotopicalAlgebra.GeneratedRecognition
