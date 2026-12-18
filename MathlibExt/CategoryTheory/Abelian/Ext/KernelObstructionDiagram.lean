/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceKernelObstructionQuotientNaturality

/-!
# Actual paired short exact sequences and their compatible coefficient maps

An object records two original short exact sequences sharing their image
object. A morphism is a pair of native short-complex morphisms whose image
components agree. The morphism group is an actual additive subgroup of the
two native Hom groups. Identity, composition and preadditivity use the
original native maps, without a comparison or exactness outcome premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext

universe u v w

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- **An actual kernel-obstruction diagram is a pair of short exact sequences.**
The original objects and maps are \(A\to B\to I\) and \(I\to D\to Q\),
with both native short exact proofs included as structural data.

Source: the two original native short-complex structures.
-/
structure KernelObstructionDiagram where
  A : C
  B : C
  I : C
  D : C
  Q : C
  i : A ⟶ B
  p : B ⟶ I
  j : I ⟶ D
  q : D ⟶ Q
  ip : i ≫ p = 0
  jq : j ≫ q = 0
  firstExact : (ShortComplex.mk i p ip).ShortExact
  secondExact : (ShortComplex.mk j q jq).ShortExact

namespace KernelObstructionDiagram

variable {C}

/-- **The first sequence of an actual diagram is its original `A → B → I`.**
Source: the displayed diagram data.
-/
abbrev first (S : KernelObstructionDiagram C) : ShortComplex C :=
  ShortComplex.mk S.i S.p S.ip

/-- **The second sequence of an actual diagram is its original `I → D → Q`.**
Source: the displayed diagram data.
-/
abbrev second (S : KernelObstructionDiagram C) : ShortComplex C :=
  ShortComplex.mk S.j S.q S.jq

/-- **Compatible actual coefficient pairs form an additive subgroup of the two native Hom groups.**
For original diagrams `S,T`, the condition is \(a_3=b_1:S.I\to T.I\).

Source: native short-complex Hom addition and the original shared image object.
-/
def homPairs (S T : KernelObstructionDiagram C) :
    AddSubgroup ((S.first ⟶ T.first) × (S.second ⟶ T.second)) where
  carrier := {f | f.1.τ₃ = f.2.τ₁}
  zero_mem' := rfl
  add_mem' := by
    intro a b ha hb
    change a.1.τ₃ + b.1.τ₃ = a.2.τ₁ + b.2.τ₁
    rw [ha, hb]
  neg_mem' := by
    intro a ha
    change -a.1.τ₃ = -a.2.τ₁
    rw [ha]

/-- **The identity coefficient pair has the actual shared identity image component.**
Source: the native identity morphisms of the two original sequences.
-/
def homId (S : KernelObstructionDiagram C) : homPairs S S := ⟨(𝟙 _, 𝟙 _), rfl⟩

/-- **Two actual compatible coefficient pairs compose in their original native order.**
For `a:S→T` and `b:T→U`, their shared image components compose as \(b_I\circ a_I\).

Source: native short-complex composition and the two actual image equalities.
-/
def homComp {S T U : KernelObstructionDiagram C} (a : homPairs S T) (b : homPairs T U) :
    homPairs S U :=
  ⟨(a.val.1 ≫ b.val.1, a.val.2 ≫ b.val.2), by
    change a.val.1.τ₃ ≫ b.val.1.τ₃ = a.val.2.τ₁ ≫ b.val.2.τ₁
    rw [a.property, b.property]⟩

/-- **The actual compatible coefficient pairs form a category.**
Identity and associativity are those of the two native short-complex maps.

Source: the original compatible pairs.
-/
instance : Category.{v} (KernelObstructionDiagram C) where
  Hom S T := homPairs S T
  id := homId
  comp := homComp
  id_comp := by
    intro S T a
    apply Subtype.ext
    apply Prod.ext <;> simp [homId, homComp]
  comp_id := by
    intro S T a
    apply Subtype.ext
    apply Prod.ext <;> simp [homId, homComp]
  assoc := by
    intro S T U V a b c
    apply Subtype.ext
    apply Prod.ext <;> simp [homComp, Category.assoc]

/-- **Actual compatible coefficient maps retain native preadditivity.**
The shared image condition is stable under addition and negation, and the
two native sequence compositions distribute over that addition.

Source: the original Hom subgroup and native short-complex preadditivity.
-/
instance : Preadditive (KernelObstructionDiagram C) where
  homGroup S T := inferInstance
  add_comp := by
    intro S T U a b c
    apply Subtype.ext
    apply Prod.ext <;> simp [homComp, Preadditive.add_comp]
  comp_add := by
    intro S T U a b c
    apply Subtype.ext
    apply Prod.ext <;> simp [homComp, Preadditive.comp_add]

end KernelObstructionDiagram

end CategoryTheory.Abelian.Ext
