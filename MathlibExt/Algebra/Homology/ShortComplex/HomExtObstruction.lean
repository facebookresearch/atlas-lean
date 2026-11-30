/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ShortComplex.ExtObstruction

/-!
# Hom-normalized Ext boundaries and lifting kernels

For S₁→S₂→S₃ short exact in abelian C, the native degree-zero Ext/Hom
equivalence gives additive maps Hom(A,S₃)→Ext¹(A,S₁) and
Hom(S₁,A)→Ext¹(S₃,A). Their kernels are exactly the ranges of composition
with S.g and S.f. Thus the actual Hom groups can be used for the lifting
problem without converting maps manually to Ext⁰.

The covariant map is postcomposition with the extension class. The
contravariant map is the native standard boundary Ext.δ at degree one,
hence the negative of extension-class composition. Negation does not
change the lifting kernel. Both maps satisfy domain/codomain and
short-exact-sequence naturality. The Hom and Ext universes are independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Abelian

universe e u v

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{e} C]
  {S T : ShortComplex C}

/-- For S short exact in abelian C and A:C, normalize the native covariant
Ext⁰→Ext¹ connecting map to the actual Hom(A,S₃) group. It sends u to
Ext.mk₀(u) composed with [S]. The Hom universe v and Ext universe e
are independent; no size or projectivity hypothesis is required. -/
def liftBoundary (hS : S.ShortExact) (A : C) :
    (A ⟶ S.X₃) →+ Ext.{e} A S.X₁ 1 :=
  (hS.extClass.postcomp A (zero_add 1)).comp Ext.addEquiv₀.symm.toAddMonoidHom

/-- The covariant Hom/Ext boundary of S at u:A→S₃ is the literal
extension-class composition in Ext¹(A,S₁), for abelian C with Ext groups. -/
@[simp]
theorem liftBoundary_apply (hS : S.ShortExact) (A : C) (u : A ⟶ S.X₃) :
    liftBoundary hS A u = (Ext.mk₀ u).comp hS.extClass (zero_add 1) := rfl

/-- For S short exact in abelian C and A:C, normalize the native standard
contravariant boundary Ext.δ at degree one to Hom(S₁,A). The result lies
in Ext¹(S₃,A), with Hom and Ext universes independent. Its sign is
the native degree-one minus sign, rather than unsigned class composition. -/
def extensionBoundary (hS : S.ShortExact) (A : C) :
    (S.X₁ ⟶ A) →+ Ext.{e} S.X₃ A 1 :=
  (Ext.δ (Y := A) hS 0 1 (zero_add 1)).comp Ext.addEquiv₀.symm.toAddMonoidHom

/-- The standard contravariant Hom/Ext boundary sends v:S₁→A to
−([S] composed with Ext.mk₀(v)) in Ext¹(S₃,A). The minus sign is
the native factor (−1)¹ in Ext.δ. -/
@[simp]
theorem extensionBoundary_apply (hS : S.ShortExact) (A : C) (v : S.X₁ ⟶ A) :
    extensionBoundary hS A v = -(hS.extClass.comp (Ext.mk₀ v) (add_zero 1)) := by
  change Ext.δ hS 0 1 (zero_add 1) (Ext.mk₀ v) = _
  simp [Ext.δ_apply, Units.smul_def]

/-- The kernel of the covariant Hom/Ext boundary for S is the range of
the native postcomposition map Hom(A,S₂)→Hom(A,S₃), l↦l≫S.g.
This is equality of subgroups of the actual Hom group in universe v. -/
theorem liftBoundary_ker (hS : S.ShortExact) (A : C) :
    (liftBoundary hS A).ker = (Preadditive.rightComp A S.g).range := by
  ext u
  change liftBoundary hS A u = 0 ↔ ∃ l : A ⟶ S.X₂, l ≫ S.g = u
  rw [liftBoundary_apply]
  exact (exists_lift_iff_extClass_comp_eq_zero hS u).symm

/-- The kernel of the native contravariant Hom/Ext boundary is the range
of the native precomposition map Hom(S₂,A)→Hom(S₁,A), r↦S.f≫r.
The degree-one minus sign leaves this subgroup unchanged. -/
theorem extensionBoundary_ker (hS : S.ShortExact) (A : C) :
    (extensionBoundary hS A).ker = (Preadditive.leftComp A S.f).range := by
  ext v
  change extensionBoundary hS A v = 0 ↔ ∃ r : S.X₂ ⟶ A, S.f ≫ r = v
  rw [extensionBoundary_apply, neg_eq_zero]
  exact (exists_extension_iff_extClass_comp_eq_zero hS v).symm

/-- For f:B→A and u:A→S₃, the covariant Hom/Ext boundary of f≫u is
the contravariant pullback of the boundary of u along Ext.mk₀(f).
All maps lie in the original abelian category C and Ext universe e. -/
theorem liftBoundary_precomp (hS : S.ShortExact) {A B : C}
    (f : B ⟶ A) (u : A ⟶ S.X₃) :
    liftBoundary hS B (f ≫ u) =
      (Ext.mk₀ f).comp (liftBoundary hS A u) (zero_add 1) := by
  rw [liftBoundary_apply, liftBoundary_apply]
  exact (Ext.mk₀_comp_mk₀_assoc f u hS.extClass).symm

/-- For v:S₁→A and f:A→B, the standard contravariant Hom/Ext boundary
of v≫f is the covariant pushforward of the boundary of v along Ext.mk₀(f).
The native degree-one minus sign is preserved by Ext composition. -/
theorem extensionBoundary_postcomp (hS : S.ShortExact) {A B : C}
    (v : S.X₁ ⟶ A) (f : A ⟶ B) :
    extensionBoundary hS B (v ≫ f) =
      (extensionBoundary hS A v).comp (Ext.mk₀ f) (add_zero 1) := by
  simp only [extensionBoundary_apply, Ext.neg_comp,
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

/-- For a map φ:S→T of short exact sequences in abelian C, the covariant
Hom/Ext boundary of u:A→S₃ is pushed along φ₁ exactly to the boundary
of u≫φ₃ for T. This is naturality of the actual Hom-normalized boundary. -/
theorem liftBoundary_naturality (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    {A : C} (u : A ⟶ S.X₃) :
    (liftBoundary hS A u).comp (Ext.mk₀ φ.τ₁) (add_zero 1) =
      liftBoundary hT A (u ≫ φ.τ₃) := by
  rw [liftBoundary_apply, liftBoundary_apply, Ext.comp_assoc_of_third_deg_zero,
    hS.extClass_naturality hT φ]
  exact Ext.mk₀_comp_mk₀_assoc u φ.τ₃ hT.extClass

/-- For φ:S→T short exact and v:T₁→A, pulling back the standard
contravariant Hom/Ext boundary of v along φ₃ gives the boundary of φ₁≫v.
The same native degree-one minus sign occurs on both sides. -/
theorem extensionBoundary_naturality (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    {A : C} (v : T.X₁ ⟶ A) :
    (Ext.mk₀ φ.τ₃).comp (extensionBoundary hT A v) (zero_add 1) =
      extensionBoundary hS A (φ.τ₁ ≫ v) := by
  rw [extensionBoundary_apply, extensionBoundary_apply, Ext.comp_neg]
  congr 1
  calc
    (Ext.mk₀ φ.τ₃).comp
        (hT.extClass.comp (Ext.mk₀ v) (add_zero 1)) (zero_add 1) =
      ((Ext.mk₀ φ.τ₃).comp hT.extClass (zero_add 1)).comp
        (Ext.mk₀ v) (add_zero 1) :=
      (Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ φ.τ₃) hT.extClass
        (Ext.mk₀ v) (zero_add 1)).symm
    _ = (hS.extClass.comp (Ext.mk₀ φ.τ₁) (add_zero 1)).comp
        (Ext.mk₀ v) (add_zero 1) :=
      congrArg (fun x : Ext.{e} S.X₃ T.X₁ 1 => x.comp (Ext.mk₀ v) (add_zero 1))
        (hS.extClass_naturality hT φ).symm
    _ = hS.extClass.comp (Ext.mk₀ (φ.τ₁ ≫ v)) (add_zero 1) := by
      rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

end CategoryTheory.ShortComplex.ShortExact
