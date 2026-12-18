/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HeterogeneousJointCokernel

/-!
# The third original image on an actual heterogeneous joint cokernel

Two original images give the native joint cokernel. Composing the third
original image with that projection gives the actual final cokernel.
Its total projection kills all three original images. Original target
maps satisfying those three annihilation equations earn its universal
descent, with no commuting-operator or image-stability premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.Limits.JointEquations

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasCokernels C] [HasBinaryCoproducts C] {X Y Z T V : C}

/-- The native third cokernel retains the original third image and first-pair projection. -/
abbrev iteratedThirdCokernel (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) : C :=
  cokernel (e ≫ jointCokernelπ b c)

/-- The actual total third-cokernel projection has the original common target as source. -/
abbrev iteratedThirdCokernelπ (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    X ⟶ iteratedThirdCokernel b c e :=
  jointCokernelπ b c ≫ cokernel.π (e ≫ jointCokernelπ b c)

/-- The first original image is annihilated by the actual total third-cokernel projection. -/
@[reassoc (attr := simp)]
theorem first_iteratedThirdCokernelπ (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    b ≫ iteratedThirdCokernelπ b c e = 0 := by
  rw [iteratedThirdCokernelπ, ← Category.assoc, first_jointCokernelπ, zero_comp]

/-- The second original image is killed independently by the same actual projection. -/
@[reassoc (attr := simp)]
theorem second_iteratedThirdCokernelπ (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    c ≫ iteratedThirdCokernelπ b c e = 0 := by
  rw [iteratedThirdCokernelπ, ← Category.assoc, second_jointCokernelπ, zero_comp]

/-- The third original image is killed by the literal final native cokernel condition. -/
@[reassoc (attr := simp)]
theorem third_iteratedThirdCokernelπ (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    e ≫ iteratedThirdCokernelπ b c e = 0 := by
  rw [iteratedThirdCokernelπ, ← Category.assoc, cokernel.condition]

/-- Three original annihilation equations earn the actual final native cokernel descent. -/
def iteratedThirdCokernelDesc (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) (q : X ⟶ V)
    (hb : b ≫ q = 0) (hc : c ≫ q = 0) (he : e ≫ q = 0) :
    iteratedThirdCokernel b c e ⟶ V :=
  cokernel.desc (e ≫ jointCokernelπ b c) (jointCokernelDesc b c q hb hc) (by
    rw [Category.assoc, jointCokernelπ_desc, he])

/-- The earned third-cokernel descent retains its original common-target projection. -/
@[reassoc (attr := simp)]
theorem iteratedThirdCokernelπ_desc (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) (q : X ⟶ V)
    (hb : b ≫ q = 0) (hc : c ≫ q = 0) (he : e ≫ q = 0) :
    iteratedThirdCokernelπ b c e ≫ iteratedThirdCokernelDesc b c e q hb hc he = q := by
  rw [iteratedThirdCokernelπ, Category.assoc, iteratedThirdCokernelDesc,
    cokernel.π_desc, jointCokernelπ_desc]

/-- The original common target determines every morphism out of the actual third cokernel. -/
theorem iteratedThirdCokernel_hom_ext (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X)
    {p q : iteratedThirdCokernel b c e ⟶ V}
    (h : iteratedThirdCokernelπ b c e ≫ p = iteratedThirdCokernelπ b c e ≫ q) : p = q :=
  (cancel_epi (iteratedThirdCokernelπ b c e)).mp h

/-- The actual descent is uniquely determined by its original total-projection equation. -/
theorem iteratedThirdCokernelDesc_unique (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) (q : X ⟶ V)
    (hb : b ≫ q = 0) (hc : c ≫ q = 0) (he : e ≫ q = 0)
    (p : iteratedThirdCokernel b c e ⟶ V) (hp : iteratedThirdCokernelπ b c e ≫ p = q) :
    p = iteratedThirdCokernelDesc b c e q hb hc he := by
  apply iteratedThirdCokernel_hom_ext b c e
  rw [hp, iteratedThirdCokernelπ_desc]

/-- The original total third-cokernel projection descends back to its actual identity. -/
theorem iteratedThirdCokernelDesc_total (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    iteratedThirdCokernelDesc b c e (iteratedThirdCokernelπ b c e)
      (first_iteratedThirdCokernelπ b c e) (second_iteratedThirdCokernelπ b c e)
      (third_iteratedThirdCokernelπ b c e) = 𝟙 (iteratedThirdCokernel b c e) := by
  apply iteratedThirdCokernel_hom_ext b c e
  rw [iteratedThirdCokernelπ_desc, Category.comp_id]

end CategoryTheory.Limits.JointEquations
