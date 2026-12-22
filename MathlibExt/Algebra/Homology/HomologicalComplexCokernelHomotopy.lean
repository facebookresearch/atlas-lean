/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Descending compatible homotopies to the actual cokernels

Two commuting maps of arrows of complexes induce the original cokernel
maps. Compatible homotopies on the domain and codomain descend through
the actual evaluated cokernel universal properties. Both terms of the
homotopy equation are retained.
-/

@[expose] public section

open CategoryTheory Limits

universe u v w

namespace HomologicalComplex

noncomputable section

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}
  {A B A' B' : HomologicalComplex C c}
  (i : A ⟶ B) (i' : A' ⟶ B')
  {f₀ g₀ : A ⟶ A'} {f₁ g₁ : B ⟶ B'}
  (hf : i ≫ f₁ = f₀ ≫ i') (hg : i ≫ g₁ = g₀ ≫ i')
  (h₀ : Homotopy f₀ g₀) (h₁ : Homotopy f₁ g₁)
  (hc : ∀ a b : ι, i.f a ≫ h₁.hom a b = h₀.hom a b ≫ i'.f b)

include h₀ hc in
/-- The component of a compatible cokernel homotopy is the actual descent
of the codomain component through the evaluated source cokernel. -/
@[expose]
def cokernelHomotopyHom (a b : ι) :
    (cokernel i).X a ⟶ (cokernel i').X b := by
  let F := CokernelCofork.ofπ (cokernel.π i) (cokernel.condition i)
  let hF := CokernelCofork.mapIsColimit F (cokernelIsCokernel i) (eval C c a)
  exact hF.desc (CokernelCofork.ofπ
    (h₁.hom a b ≫ (cokernel.π i').f b) (by
      change i.f a ≫ h₁.hom a b ≫ (cokernel.π i').f b = 0
      rw [← Category.assoc, hc, Category.assoc]
      have hz := congrArg (fun f => f.f b) (cokernel.condition i')
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, comp_zero] using
        congrArg (fun f => h₀.hom a b ≫ f) hz))

@[reassoc]
private theorem cokernelHomotopyHom_projection (a b : ι) :
    (cokernel.π i).f a ≫ cokernelHomotopyHom i i' h₀ h₁ hc a b =
      h₁.hom a b ≫ (cokernel.π i').f b := by
  let F := CokernelCofork.ofπ (cokernel.π i) (cokernel.condition i)
  let hF := CokernelCofork.mapIsColimit F (cokernelIsCokernel i) (eval C c a)
  change (eval C c a).map (cokernel.π i) ≫ hF.desc _ = _
  exact hF.fac _ WalkingParallelPair.one

private theorem cokernelMap_projection_component
    (a : ι) :
    (cokernel.π i).f a ≫ (cokernel.map i i' f₀ f₁ hf).f a =
      f₁.f a ≫ (cokernel.π i').f a := by
  have h : cokernel.π i ≫ cokernel.map i i' f₀ f₁ hf = f₁ ≫ cokernel.π i' := by
    simp only [cokernel.map, cokernel.π_desc]
  simpa only [HomologicalComplex.comp_f] using congrArg (fun f => f.f a) h

private theorem cokernelHomotopyHom_dNext (a : ι) :
    (cokernel.π i).f a ≫ dNext a (cokernelHomotopyHom i i' h₀ h₁ hc) =
      dNext a h₁.hom ≫ (cokernel.π i').f a := by
  change (cokernel.π i).f a ≫
      ((cokernel i).d a (c.next a) ≫
        cokernelHomotopyHom i i' h₀ h₁ hc (c.next a) a) =
    (B.d a (c.next a) ≫ h₁.hom (c.next a) a) ≫ (cokernel.π i').f a
  rw [← Category.assoc, (cokernel.π i).comm a (c.next a),
    Category.assoc, cokernelHomotopyHom_projection, Category.assoc]

private theorem cokernelHomotopyHom_prevD (a : ι) :
    (cokernel.π i).f a ≫ prevD a (cokernelHomotopyHom i i' h₀ h₁ hc) =
      prevD a h₁.hom ≫ (cokernel.π i').f a := by
  change (cokernel.π i).f a ≫
      (cokernelHomotopyHom i i' h₀ h₁ hc a (c.prev a) ≫
        (cokernel i').d (c.prev a) a) =
    (h₁.hom a (c.prev a) ≫ B'.d (c.prev a) a) ≫ (cokernel.π i').f a
  rw [← Category.assoc, cokernelHomotopyHom_projection, Category.assoc,
    (cokernel.π i').comm (c.prev a) a, ← Category.assoc]

/-- Compatible homotopies of the actual arrow maps descend to a homotopy
of their actual cokernel maps. No quotient model is supplied as an input. -/
def cokernelMapHomotopy :
    Homotopy (cokernel.map i i' f₀ f₁ hf) (cokernel.map i i' g₀ g₁ hg) where
  hom := cokernelHomotopyHom i i' h₀ h₁ hc
  zero a b hab := by
    apply (cancel_epi ((cokernel.π i).f a)).1
    rw [cokernelHomotopyHom_projection, h₁.zero a b hab]
    simp only [zero_comp, comp_zero]
  comm a := by
    apply (cancel_epi ((cokernel.π i).f a)).1
    rw [cokernelMap_projection_component i i' hf a, h₁.comm a]
    simp only [Preadditive.add_comp, Preadditive.comp_add]
    rw [cokernelHomotopyHom_dNext, cokernelHomotopyHom_prevD,
      cokernelMap_projection_component i i' hg a]

/-- The descended homotopy recovers the original codomain homotopy after
the actual source and target cokernel projections. -/
@[reassoc]
theorem cokernelMapHomotopy_projection (a b : ι) :
    (cokernel.π i).f a ≫ (cokernelMapHomotopy i i' hf hg h₀ h₁ hc).hom a b =
      h₁.hom a b ≫ (cokernel.π i').f b :=
  cokernelHomotopyHom_projection i i' h₀ h₁ hc a b

end

end HomologicalComplex
