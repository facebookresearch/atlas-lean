/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Sites.ConnectedComponentsRegularProduct
public import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Tactic.Group

/-!
# Components of a product of coset sheaves

On the trivial site on a one-object group, the sets of cosets `H \\ G` and `K \\ G` define
sheaves by right multiplication. The connected components of their pointwise product are
`H \\ G / K`. On representatives the quotient map takes `(g,h)` to `g * h⁻¹`, and an inverse
uses the native colimit generator of `(g,1)`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Sheaf.CosetProduct

universe u

variable {G : Type u} [Group G] (H K : Subgroup G)

local notation "J" => (⊥ : GrothendieckTopology (SingleObj G))
local notation "star" => op (SingleObj.star G)
local notation "Q(" H ")" => _root_.Quotient (QuotientGroup.rightRel H)
local notation "q(" H ", " x ")" => _root_.Quotient.mk (QuotientGroup.rightRel H) x
local notation "D" => DoubleCoset.Quotient (H : Set G) K

local instance : (J).IsLocallyConnectedSite where
  isConnected_of_mem {X} S hS := by
    obtain rfl := GrothendieckTopology.bot_covering.mp hS
    let t := (⊤ : Sieve X).arrows.categoryMk (𝟙 X) (by trivial)
    apply isConnected_of_isTerminal _ (x := t)
    refine IsTerminal.ofUniqueHom (fun a ↦ ObjectProperty.homMk
      (Over.homMk a.obj.hom (Category.comp_id _))) (fun a f ↦ ?_)
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact (Category.comp_id f.hom.left).symm.trans (Over.w f.hom)

/-- Right multiplication descends to the native right-coset quotient. -/
def rightMul (a : G) : Q(H) → Q(H) :=
  _root_.Quotient.map' (fun g ↦ g * a) (fun g h hr ↦ by
    rw [QuotientGroup.rightRel_apply, mul_inv_rev]
    simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp hr)

/-- The sheaf of cosets `H g` on the trivial group site, with restriction by right
multiplication. The section type is the native quotient by `QuotientGroup.rightRel`. -/
def cosetSheaf : Sheaf J (Type u) :=
  ⟨{ obj := fun _ ↦ Q(H)
     map := fun f ↦ ↾rightMul H f.unop
     map_id := by
       intro X
       apply ConcreteCategory.hom_ext
       intro x
       induction x using _root_.Quotient.inductionOn' with
       | _ g => change q(H, g * _) = q(H, g); simp [SingleObj.id_as_one]
     map_comp := by
       intro X Y Z f g
       apply ConcreteCategory.hom_ext
       intro x
       induction x using _root_.Quotient.inductionOn' with
       | _ a => change q(H, a * _) = q(H, (a * f.unop) * g.unop)
                simp [SingleObj.comp_as_mul, mul_assoc] }, Presheaf.isSheaf_bot _⟩

/-- A restriction on a coset representative is literally right multiplication. -/
theorem cosetSheaf_map_mk {X Y : (SingleObj G)ᵒᵖ} (f : X ⟶ Y) (a : G) :
    (cosetSheaf H).obj.map f (q(H, a)) = q(H, a * f.unop) := rfl

/-- The pointwise product has a pair of native cosets as sections and the diagonal
right multiplication as restriction. -/
def cosetPair : Sheaf J (Type u) :=
  ⟨{ obj := fun _ ↦ Q(H) × Q(K)
     map := fun f ↦ ↾fun x ↦ ((cosetSheaf H).obj.map f x.1, (cosetSheaf K).obj.map f x.2)
     map_id := by
       intro X
       apply ConcreteCategory.hom_ext
       intro x
       exact Prod.ext (ConcreteCategory.congr_hom ((cosetSheaf H).obj.map_id X) x.1)
         (ConcreteCategory.congr_hom ((cosetSheaf K).obj.map_id X) x.2)
     map_comp := by
       intro X Y Z f g
       apply ConcreteCategory.hom_ext
       intro x
       exact Prod.ext (ConcreteCategory.congr_hom ((cosetSheaf H).obj.map_comp f g) x.1)
         (ConcreteCategory.congr_hom ((cosetSheaf K).obj.map_comp f g) x.2) },
    Presheaf.isSheaf_bot _⟩

/-- First projection of the coset pair. -/
def fst : cosetPair H K ⟶ cosetSheaf H := ⟨{ app := fun _ ↦ ↾fun x ↦ x.1 }⟩

/-- Second projection of the coset pair. -/
def snd : cosetPair H K ⟶ cosetSheaf K := ⟨{ app := fun _ ↦ ↾fun x ↦ x.2 }⟩

/-- The two literal projections exhibit the coset pair as a product in the sheaf category. -/
def cosetPairIsProduct : IsLimit (BinaryFan.mk (fst H K) (snd H K)) := by
  let paired {T : Sheaf J (Type u)} (p : T ⟶ cosetSheaf H) (q : T ⟶ cosetSheaf K) :
      T.obj ⟶ (cosetPair H K).obj :=
    { app := fun X ↦ ↾fun x ↦ (p.hom.app X x, q.hom.app X x)
      naturality := by
        intro X Y k
        apply ConcreteCategory.hom_ext
        intro x
        apply Prod.ext
        · change p.hom.app Y (T.obj.map k x) = (cosetSheaf H).obj.map k (p.hom.app X x)
          exact ConcreteCategory.congr_hom (p.hom.naturality k) x
        · change q.hom.app Y (T.obj.map k x) = (cosetSheaf K).obj.map k (q.hom.app X x)
          exact ConcreteCategory.congr_hom (q.hom.naturality k) x }
  refine BinaryFan.IsLimit.mk _ (fun p q ↦ ⟨paired p q⟩) ?_ ?_ ?_
  · intros; apply Sheaf.hom_ext; ext X x; rfl
  · intros; apply Sheaf.hom_ext; ext X x; rfl
  · intro T p q m h₁ h₂
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (congrArg (fun h : T ⟶ cosetSheaf H ↦ h.hom.app X x) h₁)
      (congrArg (fun h : T ⟶ cosetSheaf K ↦ h.hom.app X x) h₂)

/-- The relative coordinate of two cosets, taken in the native double-coset quotient. -/
def relative (p : Q(H) × Q(K)) : D :=
  _root_.Quotient.liftOn₂' p.1 p.2 (fun g h ↦ DoubleCoset.mk H K (g * h⁻¹)) (by
    intro a b c d hab hcd
    exact DoubleCoset.eq.mpr
      ⟨c * a⁻¹, QuotientGroup.rightRel_apply.mp hab, (d * b⁻¹)⁻¹,
        K.inv_mem (QuotientGroup.rightRel_apply.mp hcd), by group⟩)

/-- The cocone on the coset pair takes representatives to the double coset of `g * h⁻¹`. -/
def doubleCosetCocone : Cocone (cosetPair H K).obj where
  pt := D
  ι := { app := fun _ ↦ ↾relative H K
         naturality := by
           intro X Y f
           apply ConcreteCategory.hom_ext
           rintro ⟨a,b⟩
           induction a, b using _root_.Quotient.inductionOn₂' with
           | _ g h =>
             change DoubleCoset.mk H K ((g * f.unop) * (h * f.unop)⁻¹) = _
             rw [show (g * f.unop) * (h * f.unop)⁻¹ = g * h⁻¹ by group]
             rfl }

private def regularSquareProjection : RegularSquare.square G ⟶ cosetPair H K :=
  ⟨{ app := fun _ ↦ ↾fun p ↦ (q(H, p.1), q(K, p.2))
     naturality := by intros; rfl }⟩

local notation "gen(" a ", " b ")" =>
  colimit.ι (ObjectProperty.FullSubcategory.obj (cosetPair H K)) star (q(H, a), q(K, b))

private theorem gen_translate (g h a : G) : gen(g * a, h * a) = gen(g, h) := by
  let F := (RegularSquare.square G).obj
  have e : colimit.ι F star (g * a, h * a) = colimit.ι F star (g, h) := by
    apply (RegularSquare.componentsEquiv G).injective
    rw [RegularSquare.componentsEquiv_ι, RegularSquare.componentsEquiv_ι]
    group
  let k := (regularSquareProjection H K).hom
  have e' := congrArg (fun x : colimit F ↦ colimMap k x) e
  exact (ConcreteCategory.congr_hom (ι_colimMap k star) ((g * a, h * a) : G × G)).symm.trans
    (e'.trans (ConcreteCategory.congr_hom (ι_colimMap k star) ((g, h) : G × G)))

/-- The normalized pair `(g,1)` represents a double coset in the native colimit. -/
def ofDoubleCoset : D → (π₀.{0,u,u} J).obj (cosetPair H K) :=
  _root_.Quotient.lift (fun (g : G) ↦ gen(g, 1)) (by
    intro a b hab
    obtain ⟨l, hl, r, hr, rfl⟩ := DoubleCoset.rel_iff.mp hab
    have hl' : q(H, l * a * r) = q(H, a * r) := by
      apply _root_.Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      rw [show a * r * (l * a * r)⁻¹ = l⁻¹ by group]
      exact H.inv_mem hl
    have hr' : q(K, r) = q(K, 1) := by
      apply _root_.Quotient.sound
      simpa only [QuotientGroup.rightRel_apply, one_mul] using K.inv_mem hr
    have e := gen_translate H K a 1 r
    simp only [one_mul] at e
    symm
    exact (congrArg (fun x : Q(H) ↦ colimit.ι (cosetPair H K).obj star (x, q(K, 1)))
      hl').trans ((congrArg (fun x : Q(K) ↦ colimit.ι (cosetPair H K).obj star
        (q(H, a * r), x)) hr'.symm).trans e))

/-- The connected components of the product of the coset sheaves are the native double cosets. -/
def componentsEquiv : (π₀.{0,u,u} J).obj (cosetPair H K) ≃ D where
  toFun := colimit.desc _ (doubleCosetCocone H K)
  invFun := ofDoubleCoset H K
  right_inv c := by
    induction c using _root_.Quotient.inductionOn' with
    | _ g =>
      have e := ConcreteCategory.congr_hom (colimit.ι_desc (doubleCosetCocone H K) star)
        ((q(H, g), q(K, (1 : G))) : Q(H) × Q(K))
      exact e.trans (by change DoubleCoset.mk H K (g * (1 : G)⁻¹) = _; simp)
  left_inv c := by
    obtain ⟨j, x, rfl⟩ := Types.jointly_surjective' (F := (cosetPair H K).obj) c
    have hj : j = star := Subsingleton.elim _ _
    subst j
    change Q(H) × Q(K) at x
    obtain ⟨a,b⟩ := x
    induction a, b using _root_.Quotient.inductionOn₂' with
    | _ g h =>
      have e := ConcreteCategory.congr_hom (colimit.ι_desc (doubleCosetCocone H K) star)
        ((q(H, g), q(K, h)) : Q(H) × Q(K))
      change colimit.desc _ (doubleCosetCocone H K) (gen(g, h)) =
        DoubleCoset.mk H K (g * h⁻¹) at e
      change ofDoubleCoset H K (colimit.desc _ (doubleCosetCocone H K) (gen(g, h))) = _
      rw [e]
      change gen(g * h⁻¹, 1) = gen(g, h)
      simpa only [mul_inv_cancel] using gen_translate H K g h h⁻¹

/-- On a literal colimit generator the equivalence reads the double coset of `g * h⁻¹`. -/
theorem componentsEquiv_ι (g h : G) :
    componentsEquiv H K (gen(g, h)) = DoubleCoset.mk H K (g * h⁻¹) :=
  ConcreteCategory.congr_hom (colimit.ι_desc (doubleCosetCocone H K) star)
    ((q(H, g), q(K, h)) : Q(H) × Q(K))

/-- The inverse of the literal double-coset generator is the native colimit class of `(g,1)`. -/
theorem componentsEquiv_symm_mk (g : G) :
    (componentsEquiv H K).symm (DoubleCoset.mk H K g) = gen(g, 1) := rfl

end CategoryTheory.Sheaf.CosetProduct
