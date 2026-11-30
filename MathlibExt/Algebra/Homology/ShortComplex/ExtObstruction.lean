/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Ext obstructions and the fibers of a short exact sequence

Let S₁ → S₂ → S₃ be short exact in an abelian category C with Ext groups
in universe e. A map u : A → S₃ lifts to S₂ precisely when
Ext.mk₀(u) composed with the extension class is zero. Dually, a map
v : S₁ → A extends to S₂ precisely when the extension class composed
with Ext.mk₀(v) is zero. These are degree-zero parts of the native Ext
exact sequences, converted back to literal morphisms in C.

Vanishing of the extension class is equivalent to a section, a retraction,
or a splitting. No projectivity or injectivity is required. Independently
of Ext, a chosen lift l₀ parameterizes its entire fiber by Hom(A,S₁),
through a ↦ a ≫ S.f + l₀. The dual fiber is parameterized by Hom(S₃,A).
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Abelian

universe e u v

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C] {S : ShortComplex C}

section Obstructions

variable [HasExt.{e} C]

/-- For S₁→S₂→S₃ short exact in abelian C and u:A→S₃, a lift l:A→S₂ with
l≫S.g=u exists exactly when Ext.mk₀(u) composed with [S] in Ext¹(A,S₁)
is zero. The Ext universe e is independent of the object and Hom universes. -/
theorem exists_lift_iff_extClass_comp_eq_zero (hS : S.ShortExact) {A : C}
    (u : A ⟶ S.X₃) :
    (∃ l : A ⟶ S.X₂, l ≫ S.g = u) ↔
      (Ext.mk₀ u).comp (hS.extClass : Ext.{e} S.X₃ S.X₁ 1) (zero_add 1) = 0 := by
  constructor
  · rintro ⟨l, hl⟩
    rw [← hl, ← Ext.mk₀_comp_mk₀_assoc, hS.comp_extClass, Ext.comp_zero]
  · intro hu
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ A hS
      (Ext.mk₀ u) (zero_add 1) hu
    let l : A ⟶ S.X₂ := Ext.addEquiv₀ x
    refine ⟨l, ?_⟩
    apply Ext.addEquiv₀.symm.injective
    change Ext.mk₀ (l ≫ S.g) = Ext.mk₀ u
    exact (Ext.mk₀_comp_mk₀ l S.g).symm.trans
      ((congrArg (fun z : Ext.{e} A S.X₂ 0 =>
        z.comp (Ext.mk₀ S.g) (add_zero 0)) (Ext.mk₀_addEquiv₀_apply x)).trans hx)

/-- For S₁→S₂→S₃ short exact in abelian C and v:S₁→A, an extension
l:S₂→A with S.f≫l=v exists exactly when [S] composed with Ext.mk₀(v)
is zero in Ext¹(S₃,A), with the same independently chosen Ext universe e. -/
theorem exists_extension_iff_extClass_comp_eq_zero (hS : S.ShortExact) {A : C}
    (v : S.X₁ ⟶ A) :
    (∃ l : S.X₂ ⟶ A, S.f ≫ l = v) ↔
      (hS.extClass : Ext.{e} S.X₃ S.X₁ 1).comp (Ext.mk₀ v) (add_zero 1) = 0 := by
  constructor
  · rintro ⟨l, hl⟩
    have hz :
        (hS.extClass : Ext.{e} S.X₃ S.X₁ 1).comp
          ((Ext.mk₀ S.f).comp (Ext.mk₀ l) (zero_add 0)) (add_zero 1) = 0 :=
      hS.extClass_comp_assoc (Ext.mk₀ l)
    simpa only [Ext.mk₀_comp_mk₀, hl] using hz
  · intro hv
    obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hS A
      (Ext.mk₀ v) (add_zero 1) hv
    let l : S.X₂ ⟶ A := Ext.addEquiv₀ x
    refine ⟨l, ?_⟩
    apply Ext.addEquiv₀.symm.injective
    change Ext.mk₀ (S.f ≫ l) = Ext.mk₀ v
    exact (Ext.mk₀_comp_mk₀ S.f l).symm.trans
      ((congrArg (fun z : Ext.{e} S.X₂ A 0 =>
        (Ext.mk₀ S.f).comp z (zero_add 0)) (Ext.mk₀_addEquiv₀_apply x)).trans hx)

/-- The Ext¹ class of a short exact sequence in abelian C vanishes exactly
when its epimorphism S.g has a section in C. No endpoint projectivity is assumed. -/
theorem extClass_eq_zero_iff_exists_section (hS : S.ShortExact) :
    (hS.extClass : Ext.{e} S.X₃ S.X₁ 1) = 0 ↔
      ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := by
  constructor
  · intro h
    apply (exists_lift_iff_extClass_comp_eq_zero hS (𝟙 S.X₃)).2
    exact (Ext.mk₀_id_comp hS.extClass).trans h
  · intro h
    exact (Ext.mk₀_id_comp hS.extClass).symm.trans
      ((exists_lift_iff_extClass_comp_eq_zero hS (𝟙 S.X₃)).1 h)

/-- The Ext¹ class of a short exact sequence in abelian C vanishes exactly
when its monomorphism S.f has a retraction in C. No endpoint injectivity is assumed. -/
theorem extClass_eq_zero_iff_exists_retraction (hS : S.ShortExact) :
    (hS.extClass : Ext.{e} S.X₃ S.X₁ 1) = 0 ↔
      ∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 S.X₁ := by
  constructor
  · intro h
    apply (exists_extension_iff_extClass_comp_eq_zero hS (𝟙 S.X₁)).2
    exact (Ext.comp_mk₀_id hS.extClass).trans h
  · intro h
    exact (Ext.comp_mk₀_id hS.extClass).symm.trans
      ((exists_extension_iff_extClass_comp_eq_zero hS (𝟙 S.X₁)).1 h)

/-- A zero Ext¹ class supplies a splitting of the original short exact
sequence in abelian C. The section is obtained from native Ext exactness,
and the retraction is the native exact-sequence factorization. -/
@[no_expose]
def splittingOfExtClassEqZero (hS : S.ShortExact)
    (h : (hS.extClass : Ext.{e} S.X₃ S.X₁ 1) = 0) : S.Splitting :=
  Splitting.ofExactOfSection S hS.exact
    (Classical.choose ((extClass_eq_zero_iff_exists_section hS).1 h))
    (Classical.choose_spec ((extClass_eq_zero_iff_exists_section hS).1 h))
    hS.mono_f

/-- For a short exact sequence in abelian C, its Ext¹ class vanishes if and
only if its actual arrows admit a splitting. The splitting is constructed
from the Ext exact sequence, rather than being supplied as a hypothesis. -/
theorem extClass_eq_zero_iff_nonempty_splitting (hS : S.ShortExact) :
    (hS.extClass : Ext.{e} S.X₃ S.X₁ 1) = 0 ↔ Nonempty S.Splitting := by
  constructor
  · intro h
    exact ⟨splittingOfExtClassEqZero hS h⟩
  · rintro ⟨s⟩
    exact (extClass_eq_zero_iff_exists_section hS).2 ⟨s.s, s.s_g⟩

end Obstructions

section Fibers

/-- Let S be short exact in abelian C and l₀:A→S₂ an actual morphism.
The fiber of composition with S.g over l₀≫S.g is parameterized by
Hom(A,S₁), through a↦a≫S.f+l₀. Its inverse is the unique native
factorization of l−l₀ through S.f. This construction requires no Ext groups. -/
@[no_expose]
def liftEquiv (hS : S.ShortExact) {A : C} (l₀ : A ⟶ S.X₂) :
    (A ⟶ S.X₁) ≃ {l : A ⟶ S.X₂ // l ≫ S.g = l₀ ≫ S.g} := by
  letI := hS.mono_f
  exact
    { toFun := fun a => ⟨a ≫ S.f + l₀, by
        rw [Preadditive.add_comp, Category.assoc, S.zero,
          CategoryTheory.Limits.comp_zero, zero_add]⟩
      invFun := fun l => hS.exact.lift (l.val - l₀) (by
        rw [Preadditive.sub_comp, l.property, sub_self])
      left_inv := fun a => by
        apply (cancel_mono S.f).1
        rw [ShortComplex.Exact.lift_f, add_sub_cancel_right]
      right_inv := fun l => by
        apply Subtype.ext
        have hl : (l.val - l₀) ≫ S.g = 0 := by
          rw [Preadditive.sub_comp, l.property, sub_self]
        change hS.exact.lift (l.val - l₀) hl ≫ S.f + l₀ = l.val
        exact (congrArg (fun f => f + l₀) (hS.exact.lift_f _ hl)).trans
          (sub_add_cancel l.val l₀) }

/-- The lift-fiber parameter a is realized by the literal map a≫S.f+l₀
for a short exact sequence in abelian C and any chosen morphism l₀:A→S₂. -/
@[simp]
theorem liftEquiv_val (hS : S.ShortExact) {A : C} (l₀ : A ⟶ S.X₂)
    (a : A ⟶ S.X₁) : (liftEquiv hS l₀ a).val = a ≫ S.f + l₀ := by
  unfold liftEquiv
  rfl

/-- The inverse coordinate of a map l in the fiber over l₀≫S.g is the
unique a:A→S₁ whose composition with S.f is l−l₀, in abelian C. -/
@[reassoc]
theorem liftEquiv_symm_comp_f (hS : S.ShortExact) {A : C} (l₀ : A ⟶ S.X₂)
    (l : {l : A ⟶ S.X₂ // l ≫ S.g = l₀ ≫ S.g}) :
    (liftEquiv hS l₀).symm l ≫ S.f = l.val - l₀ := by
  letI := hS.mono_f
  unfold liftEquiv
  exact hS.exact.lift_f _ _

/-- Changing the chosen lift from l₀ to l₁ translates the fiber coordinate
by the coordinate of l₁ relative to l₀. The hypothesis is the literal
equality l₁≫S.g=l₀≫S.g in the original short exact sequence in abelian C. -/
theorem liftEquiv_change_base (hS : S.ShortExact) {A : C}
    (l₀ l₁ : A ⟶ S.X₂) (h : l₁ ≫ S.g = l₀ ≫ S.g) (a : A ⟶ S.X₁) :
    (liftEquiv hS l₀).symm
        ⟨(liftEquiv hS l₁ a).val, (liftEquiv hS l₁ a).property.trans h⟩ =
      a + (liftEquiv hS l₀).symm ⟨l₁, h⟩ := by
  letI := hS.mono_f
  apply (cancel_mono S.f).1
  rw [liftEquiv_symm_comp_f, liftEquiv_val, Preadditive.add_comp,
    liftEquiv_symm_comp_f]
  exact add_sub_assoc _ _ _

/-- Let S be short exact in abelian C and r₀:S₂→A an actual morphism.
The fiber of composition with S.f over S.f≫r₀ is parameterized by
Hom(S₃,A), through a↦S.g≫a+r₀. Its inverse is the unique native
descent of r−r₀ through S.g, independently of any Ext-group setup. -/
@[no_expose]
def extensionEquiv (hS : S.ShortExact) {A : C} (r₀ : S.X₂ ⟶ A) :
    (S.X₃ ⟶ A) ≃ {r : S.X₂ ⟶ A // S.f ≫ r = S.f ≫ r₀} := by
  letI := hS.epi_g
  exact
    { toFun := fun a => ⟨S.g ≫ a + r₀, by
        rw [Preadditive.comp_add, ← Category.assoc, S.zero,
          CategoryTheory.Limits.zero_comp, zero_add]⟩
      invFun := fun r => hS.exact.desc (r.val - r₀) (by
        rw [Preadditive.comp_sub, r.property, sub_self])
      left_inv := fun a => by
        apply (cancel_epi S.g).1
        rw [ShortComplex.Exact.g_desc, add_sub_cancel_right]
      right_inv := fun r => by
        apply Subtype.ext
        have hr : S.f ≫ (r.val - r₀) = 0 := by
          rw [Preadditive.comp_sub, r.property, sub_self]
        change S.g ≫ hS.exact.desc (r.val - r₀) hr + r₀ = r.val
        exact (congrArg (fun f => f + r₀) (hS.exact.g_desc _ hr)).trans
          (sub_add_cancel r.val r₀) }

/-- The extension-fiber parameter a is realized by the map S.g≫a+r₀
for any short exact sequence in abelian C and chosen map r₀:S₂→A. -/
@[simp]
theorem extensionEquiv_val (hS : S.ShortExact) {A : C} (r₀ : S.X₂ ⟶ A)
    (a : S.X₃ ⟶ A) : (extensionEquiv hS r₀ a).val = S.g ≫ a + r₀ := by
  unfold extensionEquiv
  rfl

/-- The inverse coordinate of r in the fiber over S.f≫r₀ is the unique
a:S₃→A whose precomposition with S.g is r−r₀, in the original abelian category. -/
@[reassoc]
theorem g_comp_extensionEquiv_symm (hS : S.ShortExact) {A : C} (r₀ : S.X₂ ⟶ A)
    (r : {r : S.X₂ ⟶ A // S.f ≫ r = S.f ≫ r₀}) :
    S.g ≫ (extensionEquiv hS r₀).symm r = r.val - r₀ := by
  letI := hS.epi_g
  unfold extensionEquiv
  exact hS.exact.g_desc _ _

/-- Changing the chosen extension from r₀ to r₁ translates its coordinate
by the coordinate of r₁ relative to r₀, whenever S.f≫r₁=S.f≫r₀ in a short
exact sequence in abelian C. -/
theorem extensionEquiv_change_base (hS : S.ShortExact) {A : C}
    (r₀ r₁ : S.X₂ ⟶ A) (h : S.f ≫ r₁ = S.f ≫ r₀) (a : S.X₃ ⟶ A) :
    (extensionEquiv hS r₀).symm
        ⟨(extensionEquiv hS r₁ a).val, (extensionEquiv hS r₁ a).property.trans h⟩ =
      a + (extensionEquiv hS r₀).symm ⟨r₁, h⟩ := by
  letI := hS.epi_g
  apply (cancel_epi S.g).1
  rw [g_comp_extensionEquiv_symm, extensionEquiv_val, Preadditive.comp_add,
    g_comp_extensionEquiv_symm]
  exact add_sub_assoc _ _ _

end Fibers

end CategoryTheory.ShortComplex.ShortExact
