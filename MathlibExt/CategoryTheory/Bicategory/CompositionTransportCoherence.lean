/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportWhiskering

/-!
# Genuine coherence after changing binary composition

Five recursively pasted natural binary comparisons identify the new
pentagon with the original pentagon. The same actual comparison and the
original triangle prove the new triangle. No coherence certificate for
the replacement composition is an input.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Bicategory
namespace CategoryTheory.Bicategory.CompositionTransport
variable {B : Type u} [Bicategory.{w,v} B]
namespace Coherence
variable (d : Data (B := B))

private abbrev newComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : a ⟶ c :=
  (d.composition a b c).obj (f,g)
local infixr:80 " ⋄ " => newComp d

private abbrev comparison {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    f ≫ g ≅ f ⋄ g := (d.comparison a b c).app (f,g)

private def leftChart {a b c e : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (f ≫ g) ≫ h ≅ (f ⋄ g) ⋄ h :=
  whiskerRightIso (comparison d f g) h ≪≫ comparison d (f ⋄ g) h

private def rightChart {a b c e : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    f ≫ (g ≫ h) ≅ f ⋄ (g ⋄ h) :=
  whiskerLeftIso f (comparison d g h) ≪≫ comparison d f (g ⋄ h)

private def associator {a b c e : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (f ⋄ g) ⋄ h ≅ f ⋄ (g ⋄ h) :=
  (leftChart d f g h).symm ≪≫ (α_ f g h) ≪≫ rightChart d f g h

private abbrev whiskerRight {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    f ⋄ h ⟶ g ⋄ h := (d.composition a b c).map (η,𝟙 h)

private abbrev whiskerLeft {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    f ⋄ g ⟶ f ⋄ h := (d.composition a b c).map (𝟙 f,η)

private theorem whiskerRight_eq {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    whiskerRight d η h = (comparison d f h).inv ≫ η ▷ h ≫ (comparison d g h).hom :=
  @Obj.whiskerRight_eq B _ d ⟨a⟩ ⟨b⟩ ⟨c⟩ f g η h

private theorem whiskerLeft_eq {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    whiskerLeft d f η = (comparison d f g).inv ≫ f ◁ η ≫ (comparison d f h).hom :=
  @Obj.whiskerLeft_eq B _ d ⟨a⟩ ⟨b⟩ ⟨c⟩ f g h η

private def leftUnitor {a b : B} (f : a ⟶ b) : (𝟙 a) ⋄ f ≅ f :=
  (comparison d (𝟙 a) f).symm ≪≫ (λ_ f)

private def rightUnitor {a b : B} (f : a ⟶ b) : f ⋄ (𝟙 b) ≅ f :=
  (comparison d f (𝟙 b)).symm ≪≫ (ρ_ f)

/-- The actual left iteration chart characterizes the transported associator. -/
@[reassoc]
theorem associator_characteristic {a b c e : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (leftChart d f g h).hom ≫ (associator d f g h).hom =
      (α_ f g h).hom ≫ (rightChart d f g h).hom := by
  simp only [associator, Iso.trans_hom, Iso.symm_hom,
    Iso.hom_inv_id_assoc]

/-- Extend an actual child chart by the original right factor and the specified outer comparison. -/
def liftRight {a b c : B} {f f' : a ⟶ b} (j : f ≅ f') (g : b ⟶ c) :
    (f ≫ g) ≅ f' ⋄ g :=
  whiskerRightIso j g ≪≫ comparison d f' g

/-- Extend an actual child chart by the original left factor and the specified outer comparison. -/
def liftLeft {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c} (j : g ≅ g') :
    (f ≫ g) ≅ f ⋄ g' :=
  whiskerLeftIso f j ≪≫ comparison d f g'

private theorem liftRight_square {a b c : B} {f f' g g' : a ⟶ b}
    (j : f ≅ f') (k : g ≅ g') (η : f ⟶ g) (θ : f' ⟶ g')
    (hh : j.hom ≫ θ = η ≫ k.hom) (h : b ⟶ c) :
    (liftRight d j h).hom ≫ whiskerRight d θ h =
      η ▷ h ≫ (liftRight d k h).hom := by
  simp only [liftRight, Iso.trans_hom, whiskerRightIso_hom, whiskerRight_eq,
    Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Bicategory.comp_whiskerRight_assoc, hh, Bicategory.comp_whiskerRight_assoc]

private theorem liftLeft_square {a b c : B} (f : a ⟶ b) {g g' h h' : b ⟶ c}
    (j : g ≅ g') (k : h ≅ h') (η : g ⟶ h) (θ : g' ⟶ h')
    (hh : j.hom ≫ θ = η ≫ k.hom) :
    (liftLeft d f j).hom ≫ whiskerLeft d f θ =
      f ◁ η ≫ (liftLeft d f k).hom := by
  simp only [liftLeft, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_eq,
    Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc, hh, Bicategory.whiskerLeft_comp_assoc]

/-- The original fully left-associated four-input composite maps to its actual new realization. -/
def fourLeft {a b c e t : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    ((f ≫ g) ≫ h) ≫ i ≅ ((f ⋄ g) ⋄ h) ⋄ i :=
  liftRight d (leftChart d f g h) i

/-- The first intermediate four-input chart retains the original middle composite. -/
def fourLeftInner {a b c e t : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    (f ≫ (g ≫ h)) ≫ i ≅ (f ⋄ (g ⋄ h)) ⋄ i :=
  liftRight d (rightChart d f g h) i

/-- The second intermediate chart retains the same original long four-input composite. -/
def fourRightInner {a b c e t : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    f ≫ ((g ≫ h) ≫ i) ≅ f ⋄ ((g ⋄ h) ⋄ i) :=
  liftLeft d f (leftChart d g h i)

/-- The original fully right-associated composite maps to its actual new realization. -/
def fourRight {a b c e t : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    f ≫ (g ≫ (h ≫ i)) ≅ f ⋄ (g ⋄ (h ⋄ i)) :=
  liftLeft d f (rightChart d g h i)

/-- The balanced chart uses the actual first and last binary comparisons. -/
def fourBalanced {a b c e t : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    (f ≫ g) ≫ (h ≫ i) ≅ (f ⋄ g) ⋄ (h ⋄ i) :=
  whiskerRightIso (comparison d f g) ((h ≫ i)) ≪≫ rightChart d (f ⋄ g) h i

private theorem fourLeftInner_middle {a b c e t : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    fourLeftInner d f g h i =
      whiskerRightIso (whiskerLeftIso f (comparison d g h)) i ≪≫
        leftChart d f (g ⋄ h) i := by
  apply Iso.ext
  simp only [fourLeftInner, liftRight, leftChart, rightChart, Iso.trans_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Bicategory.comp_whiskerRight, Category.assoc]

private theorem fourRightInner_middle {a b c e t : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    fourRightInner d f g h i =
      whiskerLeftIso f (whiskerRightIso (comparison d g h) i) ≪≫
        rightChart d f (g ⋄ h) i := by
  apply Iso.ext
  simp only [fourRightInner, liftLeft, leftChart, rightChart, Iso.trans_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]

private theorem fourLeft_first {a b c e t : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    fourLeft d f g h i =
      whiskerRightIso (whiskerRightIso (comparison d f g) h) i ≪≫
        leftChart d (f ⋄ g) h i := by
  apply Iso.ext
  simp only [fourLeft, liftRight, leftChart, Iso.trans_hom,
    whiskerRightIso_hom, Bicategory.comp_whiskerRight, Category.assoc]

private theorem fourBalanced_last {a b c e t : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    fourBalanced d f g h i =
      whiskerLeftIso ((f ≫ g)) (comparison d h i) ≪≫
        leftChart d f g (h ⋄ i) := by
  apply Iso.ext
  simp only [fourBalanced, leftChart, rightChart, Iso.trans_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [Bicategory.whisker_exchange_assoc]

private theorem fourRight_last {a b c e t : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    fourRight d f g h i =
      whiskerLeftIso f (whiskerLeftIso g (comparison d h i)) ≪≫
        rightChart d f g (h ⋄ i) := by
  apply Iso.ext
  simp only [fourRight, liftLeft, rightChart, Iso.trans_hom,
    whiskerLeftIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]

/-- The first transported pentagon edge is exactly the first original associator edge. -/
@[reassoc]
theorem four_first {a b c e t : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    (fourLeft d f g h i).hom ≫ whiskerRight d (associator d f g h).hom i =
      (α_ f g h).hom ▷ i ≫ (fourLeftInner d f g h i).hom :=
  liftRight_square d _ _ _ _ (associator_characteristic d f g h) i

/-- The middle transported pentagon edge retains the original middle-argument naturality square. -/
@[reassoc]
theorem four_middle {a b c e t : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    (fourLeftInner d f g h i).hom ≫ (associator d f (g ⋄ h) i).hom =
      (α_ f ((g ≫ h)) i).hom ≫ (fourRightInner d f g h i).hom := by
  rw [fourLeftInner_middle, fourRightInner_middle]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [associator_characteristic, Bicategory.associator_naturality_middle_assoc]

/-- The last transported pentagon edge is the original last associator edge. -/
@[reassoc]
theorem four_last {a b c e t : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    (fourRightInner d f g h i).hom ≫ whiskerLeft d f (associator d g h i).hom =
      f ◁ (α_ g h i).hom ≫ (fourRight d f g h i).hom :=
  liftLeft_square d f _ _ _ _ (associator_characteristic d g h i)

/-- The upper transported pentagon edge is the original first-argument naturality square. -/
@[reassoc]
theorem four_upper {a b c e t : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    (fourLeft d f g h i).hom ≫ (associator d (f ⋄ g) h i).hom =
      (α_ ((f ≫ g)) h i).hom ≫ (fourBalanced d f g h i).hom := by
  rw [fourLeft_first]
  simp only [fourBalanced, Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [associator_characteristic, Bicategory.associator_naturality_left_assoc]

/-- The lower transported pentagon edge is the original last-argument naturality square. -/
@[reassoc]
theorem four_lower {a b c e t : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    (fourBalanced d f g h i).hom ≫ (associator d f g (h ⋄ i)).hom =
      (α_ f g ((h ≫ i))).hom ≫ (fourRight d f g h i).hom := by
  rw [fourBalanced_last, fourRight_last]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  rw [associator_characteristic, Bicategory.associator_naturality_right_assoc]

/-- The actual transported associator satisfies the pentagon, from the genuine original pentagon. -/
theorem pentagon {a b c e t : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    whiskerRight d (associator d f g h).hom i ≫
        (associator d f (g ⋄ h) i).hom ≫ whiskerLeft d f (associator d g h i).hom =
      (associator d (f ⋄ g) h i).hom ≫ (associator d f g (h ⋄ i)).hom := by
  apply (cancel_epi (fourLeft d f g h i).hom).mp
  rw [four_first_assoc, four_middle_assoc, four_last,
    four_upper_assoc, four_lower]
  simpa only [Category.assoc] using congrArg
    (fun η => η ≫ (fourRight d f g h i).hom) (Bicategory.pentagon f g h i)

/-- The same specified binary comparison transports the original triangle. -/
theorem triangle {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (associator d f (𝟙 b) g).hom ≫ whiskerLeft d f (leftUnitor d g).hom =
      whiskerRight d (rightUnitor d f).hom g := by
  have hl : (comparison d (𝟙 b) g).hom ≫ (leftUnitor d g).hom = (λ_ g).hom := by
    simp only [leftUnitor, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  have hr : (comparison d f (𝟙 b)).hom ≫ (rightUnitor d f).hom = (ρ_ f).hom := by
    simp only [rightUnitor, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  have hsL := liftLeft_square d f (comparison d (𝟙 b) g) (Iso.refl g)
    (λ_ g).hom (leftUnitor d g).hom (by simpa only [Iso.refl_hom, Category.comp_id] using hl)
  have hsR := liftRight_square d (comparison d f (𝟙 b)) (Iso.refl f)
    (ρ_ f).hom (rightUnitor d f).hom (by simpa only [Iso.refl_hom, Category.comp_id] using hr) g
  have hL : (rightChart d f (𝟙 b) g).hom ≫ whiskerLeft d f (leftUnitor d g).hom =
      f ◁ (λ_ g).hom ≫ (comparison d f g).hom := by
    simpa only [liftLeft, rightChart, Iso.trans_hom, Iso.refl_hom,
      whiskerLeftIso_hom, Bicategory.whiskerLeft_id, Category.id_comp] using hsL
  have hR : (leftChart d f (𝟙 b) g).hom ≫ whiskerRight d (rightUnitor d f).hom g =
      (ρ_ f).hom ▷ g ≫ (comparison d f g).hom := by
    simpa only [liftRight, leftChart, Iso.trans_hom, Iso.refl_hom,
      whiskerRightIso_hom, Bicategory.id_whiskerRight, Category.id_comp] using hsR
  apply (cancel_epi (leftChart d f (𝟙 b) g).hom).mp
  rw [← Category.assoc, associator_characteristic, Category.assoc, hL, hR]
  rw [← Category.assoc, Bicategory.triangle]

end Coherence

namespace Obj
variable (d : Data (B := B))

/-- The specified transported associator satisfies the actual new pentagon. -/
theorem pentagon {a b c e t : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) (i : e ⟶ t) :
    whiskerRight d (associator d f g h).hom i ≫
        (associator d f (g ≫ h) i).hom ≫ whiskerLeft d f (associator d g h i).hom =
      (associator d (f ≫ g) h i).hom ≫ (associator d f g (h ≫ i)).hom :=
  @Coherence.pentagon B _ d a.value b.value c.value e.value t.value f g h i

/-- The specified transported units and associator satisfy the actual new triangle. -/
theorem triangle {a b c : Obj d} (f : a ⟶ b) (g : b ⟶ c) :
    (associator d f (𝟙 b) g).hom ≫ whiskerLeft d f (leftUnitor d g).hom =
      whiskerRight d (rightUnitor d f).hom g :=
  @Coherence.triangle B _ d a.value b.value c.value f g

end Obj
end CategoryTheory.Bicategory.CompositionTransport
