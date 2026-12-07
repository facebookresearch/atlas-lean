/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialHolimTriangles
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public meta import Lean.Elab.Tactic.Omega

/-!
# Actual cochain kernel maps into native shifted-cone fibers

For a cochain map f : X→Y, the native fiber is cone(f)[-1]. An actual cochain
map k : K→X with kf=0 maps to this fiber through the native left inclusion and
zero right component. Its two native projection formulas determine the map.

The actual arrow square (f,id) maps this fiber to cone(id Y)[-1]. Together
with an actual short exact sequence K→X→Y, this will give the native acyclic
quotient certificate for the kernel-to-fiber quasi-isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.NativeKernelFiber

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K X Y X' Y' : CochainComplex C ℤ} (f : X ⟶ Y)

private theorem predecessor : ∀ j : ℤ, ∃ i, (ComplexShape.up ℤ).Rel i j :=
  fun j => ⟨j - 1, by change j - 1 + 1 = j; omega⟩

abbrev fiber : CochainComplex C ℤ := (CochainComplex.shiftFunctor C (-1)).obj (mappingCone f)

def first (i : ℤ) : (fiber f).X i ⟶ X.X i :=
  (mappingCone.fst f).1.v (i - 1) i (by omega)

def second (i : ℤ) : (fiber f).X i ⟶ Y.X (i - 1) :=
  (mappingCone.snd f).v (i - 1) (i - 1) (add_zero _)

/-- The actual kernel cochain map has the original left component and zero
right component in the actual native fiber. -/
def inclusion (k : K ⟶ X) (hk : k ≫ f = 0) : K ⟶ fiber f where
  f i := k.f i ≫ (mappingCone.inl f).v i (i - 1) (by omega)
  comm' := by
    intro i j hij
    obtain rfl : j = i + 1 := hij.symm
    symm
    have hki : k.f i ≫ f.f i = 0 := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
        congrArg (fun a => a.f i) hk
    change (k.f i ≫ (mappingCone.inl f).v i (i - 1) (by omega)) ≫
        -((mappingCone f).d (i - 1) i) = _
    rw [Category.assoc, Preadditive.comp_neg,
      mappingCone.inl_v_d f i (i - 1) (i + 1) (by omega) (by omega)]
    simp only [Preadditive.comp_sub, neg_sub, Category.assoc,
      hki, CategoryTheory.Limits.zero_comp, sub_zero]
    rw [← Category.assoc, ← k.comm]

@[reassoc]
theorem inclusion_first (k : K ⟶ X) (hk : k ≫ f = 0) (i : ℤ) :
    (inclusion f k hk).f i ≫ first f i = k.f i := by
  simp only [inclusion, first, Category.assoc, mappingCone.inl_v_fst_v, Category.comp_id]

@[reassoc]
theorem inclusion_second (k : K ⟶ X) (hk : k ≫ f = 0) (i : ℤ) :
    (inclusion f k hk).f i ≫ second f i = 0 := by
  simp only [inclusion, second, Category.assoc, mappingCone.inl_v_snd_v,
    CategoryTheory.Limits.comp_zero]

/-- The two native projections determine maps into every actual fiber degree. -/
theorem ext_to {A : C} (i : ℤ) (u v : A ⟶ (fiber f).X i)
    (h₁ : u ≫ first f i = v ≫ first f i) (h₂ : u ≫ second f i = v ≫ second f i) : u = v :=
  (mappingCone.ext_to_iff f (i - 1) i (by omega) u v).2 ⟨h₁, h₂⟩

/-- The original two native inclusions determine maps out of an actual fiber degree. -/
theorem ext_from {A : C} (i : ℤ) (u v : (fiber f).X i ⟶ A)
    (h₁ : (mappingCone.inl f).v i (i - 1) (by omega) ≫ u =
      (mappingCone.inl f).v i (i - 1) (by omega) ≫ v)
    (h₂ : (mappingCone.inr f).f (i - 1) ≫ u = (mappingCone.inr f).f (i - 1) ≫ v) : u = v :=
  (mappingCone.ext_from_iff f i (i - 1) (by omega) u v).2 ⟨h₁, h₂⟩

/-- The native shifted cone map of an actual cochain arrow square. -/
def map (g : X' ⟶ Y') (a : Arrow.mk f ⟶ Arrow.mk g) : fiber f ⟶ fiber g :=
  (CochainComplex.shiftFunctor C (-1)).map (homotopyCofiber.mapArrowHom f g predecessor a)

@[reassoc]
theorem map_first (g : X' ⟶ Y') (a : Arrow.mk f ⟶ Arrow.mk g) (i : ℤ) :
    (map f g a).f i ≫ first g i = first f i ≫ a.left.f i := by
  change (homotopyCofiber.mapArrowHom f g predecessor a).f (i - 1) ≫
      (mappingCone.fst g).1.v (i - 1) i (by omega) = _
  simpa only [first] using mappingCone.mapArrowHom_first f g a (i - 1) i (by omega)

@[reassoc]
theorem map_second (g : X' ⟶ Y') (a : Arrow.mk f ⟶ Arrow.mk g) (i : ℤ) :
    (map f g a).f i ≫ second g i = second f i ≫ a.right.f (i - 1) := by
  change (homotopyCofiber.mapArrowHom f g predecessor a).f (i - 1) ≫
      (mappingCone.snd g).v (i - 1) (i - 1) (add_zero _) = _
  simpa only [second] using mappingCone.mapArrowHom_second f g a (i - 1)

/-- The actual quotient arrow square sends the left component through f and
retains the right component. -/
def quotient : fiber f ⟶ fiber (𝟙 Y) :=
  map f (𝟙 Y) (Arrow.homMk f (𝟙 Y) (by simp))

@[reassoc]
theorem quotient_first (i : ℤ) :
    (quotient f).f i ≫ first (𝟙 Y) i = first f i ≫ f.f i := by
  simpa only [quotient, Arrow.homMk_left] using
    map_first f (𝟙 Y) (Arrow.homMk f (𝟙 Y) (by simp)) i

@[reassoc]
theorem quotient_second (i : ℤ) : (quotient f).f i ≫ second (𝟙 Y) i = second f i := by
  simpa only [quotient, Arrow.homMk_right, HomologicalComplex.id_f, Category.comp_id] using
    map_second f (𝟙 Y) (Arrow.homMk f (𝟙 Y) (by simp)) i

@[reassoc]
theorem inl_quotient (i : ℤ) :
    (mappingCone.inl f).v i (i - 1) (by omega) ≫ (quotient f).f i =
      f.f i ≫ (mappingCone.inl (𝟙 Y)).v i (i - 1) (by omega) := by
  apply ext_to (𝟙 Y) i
  · simp only [Category.assoc, quotient_first, first, mappingCone.inl_v_fst_v,
      Category.id_comp, Category.comp_id]
  · simp only [Category.assoc, quotient_second, second, mappingCone.inl_v_snd_v,
      CategoryTheory.Limits.comp_zero]

@[reassoc]
theorem inr_quotient (i : ℤ) :
    (mappingCone.inr f).f (i - 1) ≫ (quotient f).f i = (mappingCone.inr (𝟙 Y)).f (i - 1) := by
  apply ext_to (𝟙 Y) i
  · simp only [Category.assoc, quotient_first, first, mappingCone.inr_f_fst_v,
      CategoryTheory.Limits.zero_comp]
  · simp only [Category.assoc, quotient_second, second, mappingCone.inr_f_snd_v]

theorem inclusion_quotient (k : K ⟶ X) (hk : k ≫ f = 0) :
    inclusion f k hk ≫ quotient f = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ext_to (𝟙 Y) i
  · have hki : k.f i ≫ f.f i = 0 := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
        congrArg (fun a => a.f i) hk
    simp only [HomologicalComplex.comp_f, Category.assoc, quotient_first,
      inclusion_first_assoc, hki, HomologicalComplex.zero_f, CategoryTheory.Limits.zero_comp]
  · simp only [HomologicalComplex.comp_f, Category.assoc, quotient_second,
      inclusion_second, HomologicalComplex.zero_f, CategoryTheory.Limits.zero_comp]

end CochainComplex.NativeKernelFiber
