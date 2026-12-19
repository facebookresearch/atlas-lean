/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Sites.ConnectedComponents
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Limits.IsConnected
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Connected components of the square of the regular group sheaf

On the trivial site on a one-object group, the two projections of the product of
regular action sheaves have connected targets. The product itself has one component
for each group element: `(g,h)` has invariant `g * h⁻¹` under simultaneous right
translation and is in the orbit of `(g * h⁻¹,1)`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Sheaf.RegularSquare

universe u

variable (G : Type u) [Group G]

local notation "J" => (⊥ : GrothendieckTopology (SingleObj G))
local notation "star" => op (SingleObj.star G)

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

/-- The regular representable on the trivial group site. -/
abbrev regular : Sheaf J (Type u) :=
  ⟨yoneda.obj (SingleObj.star G), Presheaf.isSheaf_bot _⟩

local notation "R" => (regular G)

/-- The pointwise square of the representable on the trivial group site, with diagonal action. -/
def square : Sheaf J (Type u) :=
  ⟨{ obj := fun _ ↦ G × G
     map := fun f ↦ ↾fun x ↦ (x.1 * f.unop, x.2 * f.unop)
     map_id := by intros; ext x <;> simp [SingleObj.id_as_one]
     map_comp := by intros; ext x <;> simp [SingleObj.comp_as_mul, mul_assoc] },
    Presheaf.isSheaf_bot _⟩

/-- The first projection from the pointwise square to the regular representable sheaf. -/
def fst : square G ⟶ R := ⟨{ app := fun _ ↦ ↾fun x ↦ x.1, naturality := by intros; rfl }⟩

/-- The second projection from the pointwise square to the regular representable sheaf. -/
def snd : square G ⟶ R := ⟨{ app := fun _ ↦ ↾fun x ↦ x.2, naturality := by intros; rfl }⟩

/-- The pointwise square with these projections is a product in the sheaf category. -/
def squareIsProduct : IsLimit (BinaryFan.mk (fst G) (snd G)) := by
  let paired {T : Sheaf J (Type u)} (f g : T ⟶ R) : T.obj ⟶ (square G).obj :=
    { app := fun X ↦ ↾fun x ↦ (f.hom.app X x, g.hom.app X x)
      naturality := by
        intro X Y k
        apply ConcreteCategory.hom_ext
        intro x
        apply Prod.ext
        · change f.hom.app Y (T.obj.map k x) = (R).obj.map k (f.hom.app X x)
          exact ConcreteCategory.congr_hom (f.hom.naturality k) x
        · change g.hom.app Y (T.obj.map k x) = (R).obj.map k (g.hom.app X x)
          exact ConcreteCategory.congr_hom (g.hom.naturality k) x }
  refine BinaryFan.IsLimit.mk _ (fun f g ↦ ⟨paired f g⟩) ?_ ?_ ?_
  · intros; apply Sheaf.hom_ext; ext X x; rfl
  · intros; apply Sheaf.hom_ext; ext X x; rfl
  · intro T f g m h₁ h₂
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext
      (congrArg (fun h : T ⟶ R ↦ h.hom.app X x) h₁)
      (congrArg (fun h : T ⟶ R ↦ h.hom.app X x) h₂)

/-- A pair of sections maps to its invariant under simultaneous right multiplication. -/
def orbitCocone : Cocone (square G).obj where
  pt := G
  ι := { app := fun _ ↦ ↾fun x ↦ x.1 * x.2⁻¹
         naturality := by
           intro X Y f
           ext x
           change (x.1 * f.unop) * (x.2 * f.unop)⁻¹ = x.1 * x.2⁻¹
           simp [mul_inv_rev, mul_assoc] }

/-- The orbit calculation on the native components of the product sheaf. -/
def componentsEquiv : (π₀.{0, u, u} J).obj (square G) ≃ G where
  toFun := colimit.desc (square G).obj (orbitCocone G)
  invFun g := colimit.ι (square G).obj star (g, 1)
  right_inv g := by
    have h := ConcreteCategory.congr_hom
      (colimit.ι_desc (orbitCocone G) star) ((g, 1) : G × G)
    exact h.trans (by change g * (1 : G)⁻¹ = g; simp)
  left_inv c := by
    obtain ⟨j, x, rfl⟩ := Types.jointly_surjective' (F := (square G).obj) c
    have hj : j = star := Subsingleton.elim _ _
    subst j
    change G × G at x
    have h : (colimit.desc (square G).obj (orbitCocone G))
        (colimit.ι (square G).obj star x) = x.1 * x.2⁻¹ :=
      ConcreteCategory.congr_hom (colimit.ι_desc (orbitCocone G) star) x
    let f : star ⟶ star := (show SingleObj.star G ⟶ SingleObj.star G from x.2⁻¹).op
    have hw := ConcreteCategory.congr_hom (colimit.w (square G).obj f) x
    change colimit.ι (square G).obj star (x.1 * x.2⁻¹, x.2 * x.2⁻¹) = _ at hw
    exact (congrArg (fun g : G ↦ colimit.ι (square G).obj star (g, 1)) h).trans
      (by simpa only [mul_inv_cancel] using hw)

/-- The invariant reads `g * h⁻¹` on the literal native colimit generator of `(g,h)`. -/
theorem componentsEquiv_ι (x : G × G) :
    componentsEquiv G (colimit.ι (square G).obj star x) = x.1 * x.2⁻¹ :=
  ConcreteCategory.congr_hom (colimit.ι_desc (orbitCocone G) star) x

/-- Each regular representable has exactly one component. -/
theorem regular_components_subsingleton : Subsingleton ((π₀.{0, u, u} J).obj R) := by
  have eqOne (c : (π₀.{0, u, u} J).obj R) : c = colimit.ι (R).obj star (1 : G) := by
    obtain ⟨j, x, rfl⟩ := Types.jointly_surjective' (F := (R).obj) c
    have hj : j = star := Subsingleton.elim _ _
    subst j
    change G at x
    let f : star ⟶ star := (show SingleObj.star G ⟶ SingleObj.star G from x).op
    have h := ConcreteCategory.congr_hom (colimit.w (R).obj f) (1 : G)
    change colimit.ι (R).obj star ((1 : G) * x) = colimit.ι (R).obj star (1 : G) at h
    simpa only [one_mul] using h
  exact ⟨fun a b ↦ (eqOne a).trans (eqOne b).symm⟩

/-- On the product computed by the pointwise square, the map to the native product
of components, induced by the two projections, is not injective for a nontrivial group. -/
theorem not_injective_productMap [Nontrivial G] :
    ¬ Function.Injective
      (prod.lift ((π₀.{0, u, u} J).map (fst G)) ((π₀.{0, u, u} J).map (snd G))) := by
  let := regular_components_subsingleton G
  let : Subsingleton ((π₀.{0, u, u} J).obj R ⨯ (π₀.{0, u, u} J).obj R) :=
    (Types.binaryProductIso _ _).toEquiv.injective.subsingleton
  obtain ⟨g, h⟩ := exists_ne (1 : G)
  intro hmap
  apply h
  exact (componentsEquiv G).symm.injective
    (hmap (Subsingleton.elim _ _) : (componentsEquiv G).symm g = (componentsEquiv G).symm 1)

/-- The native components functor does not preserve the binary product of regular sheaves. -/
theorem not_preserves_regular_product [Nontrivial G] :
    ¬ PreservesLimit (pair R R) (π₀.{0, u, u} J) := by
  intro hp
  let := hp
  let h := mapIsLimitOfPreservesOfIsLimit (π₀.{0, u, u} J) _ _ (squareIsProduct G)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let a : PUnit ⟶ (π₀.{0, u, u} J).obj (square G) := ↾fun _ ↦ (componentsEquiv G).symm g
  let b : PUnit ⟶ (π₀.{0, u, u} J).obj (square G) := ↾fun _ ↦ (componentsEquiv G).symm 1
  let := regular_components_subsingleton G
  have hab : a = b := BinaryFan.IsLimit.hom_ext h
    (ConcreteCategory.hom_ext _ _ (fun _ ↦ Subsingleton.elim _ _))
    (ConcreteCategory.hom_ext _ _ (fun _ ↦ Subsingleton.elim _ _))
  exact hg ((componentsEquiv G).symm.injective (ConcreteCategory.congr_hom hab PUnit.unit))

end CategoryTheory.Sheaf.RegularSquare
