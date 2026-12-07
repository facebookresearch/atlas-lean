/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Tricategory.Gray.StrictFunctor.Ext
public import MathlibExt.CategoryTheory.Tricategory.Gray.StrictFunctor.OfStrictPseudofunctor
public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Additivity
public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Comparison
public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.EqualityIso
public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.RectangleUnits
public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.ProductNaturality
public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Pseudofunctor
public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Inclusions
import all MathlibExt.CategoryTheory.Tricategory.Gray.StrictFunctor.Ext
import all MathlibExt.CategoryTheory.Tricategory.Gray.StrictFunctor.OfStrictPseudofunctor
import all MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Additivity
import all MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Comparison
import all MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.EqualityIso
import all MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.RectangleUnits
import all MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.ProductNaturality
import all MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Pseudofunctor

/-!
# Clients of the cubical-functor extension modules

Clients of the prescribed-object strict-functor extensions, the native Iso
forms of Gurski's additivity axioms, the rectangle comparison and its two
strict evaluations, the product source recipes, and the chosen cartesian
prelax functor of a cubical functor together with its identity and composite
comparisons and their two unit laws (Gurski Definition 5.2.1 and Proposition
5.2.2 as context; no bundled pseudofunctor is assembled and the associativity
law is not exercised, because the imported modules do not supply either). The
fixed-axis strict inclusions are reached through the re-exporting facade, so
the facade's own import is exercised as well.

Coverage: the `example` clients below use only the public API of the imported
extension modules. The command after them reads the declaration bodies in
their owning modules, which is why those eight modules are also taken by
`import all`.

The command at the end reads the actual bodies of the exported declarations in
the owning modules and checks that each is present, sorry-free and proved from
the three standard axioms only.
-/

open CategoryTheory CategoryTheory.Bicategory Category

universe wA vA uA wB vB uB wC vC uC

section StrictFunctors

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {C : Type uC} [Bicategory.{wC, vC} C]

/-- The converted native strict pseudofunctor keeps its own object map. -/
example (F : StrictPseudofunctor A C) : Gray.StrictFunctor A C F.obj :=
  Gray.StrictFunctor.ofStrictPseudofunctor F

example (F : StrictPseudofunctor A C) {a b : A} (f : a ⟶ b) :
    (Gray.StrictFunctor.ofStrictPseudofunctor F).map f = F.map f :=
  Gray.StrictFunctor.ofStrictPseudofunctor_map F f

example (F : StrictPseudofunctor A C) {a b : A} {f g : a ⟶ b} (eta : f ⟶ g) :
    (Gray.StrictFunctor.ofStrictPseudofunctor F).map₂ eta = F.map₂ eta :=
  Gray.StrictFunctor.ofStrictPseudofunctor_map₂ F eta

section Strict

variable [Bicategory.Strict A] [Bicategory.Strict C]

example (F : StrictPseudofunctor A C) :
    (Gray.StrictFunctor.ofStrictPseudofunctor F).toStrictPseudofunctor.toPseudofunctor =
      F.toPseudofunctor :=
  Gray.StrictFunctor.ofStrictPseudofunctor_toPseudofunctor F

example {obj : A → C} (F : Gray.StrictFunctor A C obj) :
    Gray.StrictFunctor.ofStrictPseudofunctor F.toStrictPseudofunctor = F :=
  Gray.StrictFunctor.ofStrictPseudofunctor_toStrictPseudofunctor F

/-- Two prescribed-object strict functors with equal object maps and equal cell
actions are identified, with the object equality supplied separately. -/
example {obj obj' : A → C} {F : Gray.StrictFunctor A C obj}
    {G : Gray.StrictFunctor A C obj'} (hObj : obj = obj')
    (hMap : ∀ {a b : A} (f : a ⟶ b), HEq (F.map f) (G.map f))
    (hMap₂ : ∀ {a b : A} {f g : a ⟶ b} (Γ : f ⟶ g), HEq (F.map₂ Γ) (G.map₂ Γ)) :
    HEq F G :=
  Gray.StrictFunctor.hext hObj hMap hMap₂

/-- The conversion is a section of the underlying strict pseudofunctor, so the
extensionality lemma applies to it at the same prescribed object map. -/
example {obj : A → C} (F G : Gray.StrictFunctor A C obj)
    (hMap : ∀ {a b : A} (f : a ⟶ b), HEq (F.map f) (G.map f))
    (hMap₂ : ∀ {a b : A} {f g : a ⟶ b} (Γ : f ⟶ g), HEq (F.map₂ Γ) (G.map₂ Γ)) :
    HEq (Gray.StrictFunctor.ofStrictPseudofunctor F.toStrictPseudofunctor) G := by
  rw [Gray.StrictFunctor.ofStrictPseudofunctor_toStrictPseudofunctor F]
  exact Gray.StrictFunctor.hext rfl hMap hMap₂

end Strict

end StrictFunctors

section Rectangles

variable {D : Type uA} [Bicategory.{wA, vA} D]

/-- The rectangle comparison of a middle Iso and two unchanged outer edges. -/
example {x₀ x₁ x₂ y₁ y₂ z₂ : D} (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂) (d : x₂ ⟶ y₂)
    (e : x₁ ⟶ y₁) (t : y₁ ⟶ y₂) (v : y₂ ⟶ z₂) (ab : x₀ ⟶ x₂) (dv : x₂ ⟶ z₂)
    (hab : ab = a ≫ b) (hdv : dv = d ≫ v) (γ : b ≫ d ≅ e ≫ t) :
    ab ≫ dv ≅ (a ≫ e) ≫ (t ≫ v) :=
  Gray.CubicalData.rectangleComparison a b d e t v ab dv hab hdv γ

section StrictTarget

variable [Bicategory.Strict D]

/-- In a strict target an equality-transport middle gives an equality-transport
comparison, so the rectangle has no residual coherence content. -/
example {x₀ x₁ x₂ y₁ y₂ z₂ : D} (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂) (d : x₂ ⟶ y₂)
    (e : x₁ ⟶ y₁) (t : y₁ ⟶ y₂) (v : y₂ ⟶ z₂) (ab : x₀ ⟶ x₂) (dv : x₂ ⟶ z₂)
    (hab : ab = a ≫ b) (hdv : dv = d ≫ v) (hγ : b ≫ d = e ≫ t) :
    ∃ H : ab ≫ dv = (a ≫ e) ≫ (t ≫ v),
      Gray.CubicalData.rectangleComparison a b d e t v ab dv hab hdv (eqToIso hγ) =
        eqToIso H :=
  Gray.CubicalData.rectangleComparison_eqToIso a b d e t v ab dv hab hdv hγ

/-- With identity outer margins the comparison is the given middle Iso up to the
two endpoint transports. -/
example {x x₂ y₁ y₂ : D} (b : x ⟶ x₂) (d : x₂ ⟶ y₂) (e : x ⟶ y₁) (t : y₁ ⟶ y₂)
    (gamma : b ≫ d ≅ e ≫ t) (hab : b = 𝟙 x ≫ b) (hdv : d = d ≫ 𝟙 y₂) :
    Gray.CubicalData.rectangleComparison (𝟙 x) b d e t (𝟙 y₂) b d hab hdv gamma =
      eqToIso (show b ≫ d = b ≫ d from rfl) ≪≫ gamma ≪≫
        (eqToIso (show (𝟙 x ≫ e) ≫ (t ≫ 𝟙 y₂) = e ≫ t by simp)).symm :=
  Gray.CubicalData.rectangleComparison_units (𝟙 x) b d e t (𝟙 y₂) b d hab hdv rfl rfl gamma

end StrictTarget

end Rectangles

section ProductSources

variable {A : Type uA} [Bicategory.{wA, vA} A] [Bicategory.Strict A]
  {B : Type uB} [Bicategory.{wB, vB} B] [Bicategory.Strict B]

example {a b : A} {f g : a ⟶ b} (eta : f ⟶ g) :
    eqToHom (Category.id_comp f).symm ≫ (𝟙 a ◁ eta) ≫ eqToHom (Category.id_comp g) = eta :=
  Gray.leftUnit_source_square eta

example {a b : A} {f g : a ⟶ b} (eta : f ⟶ g) :
    eqToHom (Category.comp_id f).symm ≫ (eta ▷ 𝟙 b) ≫ eqToHom (Category.comp_id g) = eta :=
  Gray.rightUnit_source_square eta

/-- Both axis orders have the same composite source one-cell on the product. -/
example {a a' : A} (f : a ⟶ a') {b b' : B} (g : b ⟶ b') :
    (((𝟙 a, g) : ((a, b) : A × B) ⟶ (a, b')) ≫ ((f, 𝟙 b') : (a, b') ⟶ (a', b')) :
        ((a, b) : A × B) ⟶ (a', b')) =
      (((f, 𝟙 b) : ((a, b) : A × B) ⟶ (a', b)) ≫ ((𝟙 a', g) : (a', b) ⟶ (a', b')) :
        ((a, b) : A × B) ⟶ (a', b')) :=
  (Gray.bThenA_source_eq f g).trans (Gray.aThenB_source_eq f g).symm

example {a a' : A} {f f' : a ⟶ a'} (alpha : f ⟶ f') {b b' : B} {g g' : b ⟶ b'} (beta : g ⟶ g') :
    let u : ((a, b) : A × B) ⟶ (a, b') := (𝟙 a, g)
    let u' : ((a, b) : A × B) ⟶ (a, b') := (𝟙 a, g')
    let v : ((a, b') : A × B) ⟶ (a', b') := (f, 𝟙 b')
    let v' : ((a, b') : A × B) ⟶ (a', b') := (f', 𝟙 b')
    let alphaU : u ⟶ u' := (𝟙 (𝟙 a), beta)
    let alphaV : v ⟶ v' := (alpha, 𝟙 (𝟙 b'))
    eqToHom (Gray.bThenA_source_eq f g).symm ≫
        ((alphaU ▷ v) ≫ (u' ◁ alphaV)) ≫ eqToHom (Gray.bThenA_source_eq f' g') =
      ((alpha, beta) : ((f, g) : ((a, b) : A × B) ⟶ (a', b')) ⟶ (f', g')) :=
  Gray.bThenA_source_naturality alpha beta

example {a a' : A} {f f' : a ⟶ a'} (alpha : f ⟶ f') {b b' : B} {g g' : b ⟶ b'} (beta : g ⟶ g') :
    let u : ((a, b) : A × B) ⟶ (a', b) := (f, 𝟙 b)
    let u' : ((a, b) : A × B) ⟶ (a', b) := (f', 𝟙 b)
    let v : ((a', b) : A × B) ⟶ (a', b') := (𝟙 a', g)
    let v' : ((a', b) : A × B) ⟶ (a', b') := (𝟙 a', g')
    let alphaU : u ⟶ u' := (alpha, 𝟙 (𝟙 b))
    let alphaV : v ⟶ v' := (𝟙 (𝟙 a'), beta)
    eqToHom (Gray.aThenB_source_eq f g).symm ≫
        ((alphaU ▷ v) ≫ (u' ◁ alphaV)) ≫ eqToHom (Gray.aThenB_source_eq f' g') =
      ((alpha, beta) : ((f, g) : ((a, b) : A × B) ⟶ (a', b')) ⟶ (f', g')) :=
  Gray.aThenB_source_naturality alpha beta

end ProductSources

section CartesianPseudofunctor

variable {A : Type uA} [Bicategory.{wA, vA} A] [Bicategory.Strict A]
  {B : Type uB} [Bicategory.{wB, vB} B] [Bicategory.Strict B]
  {C : Type uC} [Bicategory.{wC, vC} C] [Bicategory.Strict C]
  {obj : A → B → C}

/-- The cartesian one-cell map is the second-variable image followed by the
first-variable image, as in Gurski's convention. -/
example (F : Gray.CubicalData A B C obj) {p q : A × B} (f : p ⟶ q) :
    F.productMap f = (F.right p.1).map f.2 ≫ (F.left q.2).map f.1 := rfl

example (F : Gray.CubicalData A B C obj) {p q : A × B} (f : p ⟶ q) :
    F.productMap₂ (𝟙 f) = 𝟙 (F.productMap f) :=
  F.productMap₂_id f

example (F : Gray.CubicalData A B C obj) {p q : A × B} {f g h : p ⟶ q} (α : f ⟶ g) (β : g ⟶ h) :
    F.productMap₂ (α ≫ β) = F.productMap₂ α ≫ F.productMap₂ β :=
  F.productMap₂_comp α β

example (F : Gray.CubicalData A B C obj) : PrelaxFunctor (A × B) C := F.productPrelax

example (F : Gray.CubicalData A B C obj) (p : A × B) :
    F.productMap (𝟙 p) = 𝟙 (obj p.1 p.2) :=
  F.productMap_id p

example (F : Gray.CubicalData A B C obj) (p : A × B) :
    F.productMap (𝟙 p) ≅ 𝟙 (obj p.1 p.2) :=
  F.productMapId p

example (F : Gray.CubicalData A B C obj) {a a' a'' : A} {b b' b'' : B}
    (f₁ : a ⟶ a') (g₁ : a' ⟶ a'') (f₂ : b ⟶ b') (g₂ : b' ⟶ b'') :
    (F.right a).map (f₂ ≫ g₂) ≫ (F.left b'').map (f₁ ≫ g₁) ≅
      ((F.right a).map f₂ ≫ (F.right a).map g₂) ≫
        ((F.left b'').map f₁ ≫ (F.left b'').map g₁) :=
  F.axisMapCompIso f₁ g₁ f₂ g₂

example (F : Gray.CubicalData A B C obj) {p q r : A × B} (f : p ⟶ q) (g : q ⟶ r) :
    F.productMap (f ≫ g) ≅ F.productMap f ≫ F.productMap g :=
  F.productMapComp f g

/-- On a cubical functor the two unit comparisons are equality transports, which
is what the prelax data needs to extend to a pseudofunctor. -/
example (F : Gray.CubicalData A B C obj) (hF : Gray.IsCubical F) {p q : A × B} (g : p ⟶ q) :
    F.productMapComp (𝟙 p) g =
      eqToIso ((congrArg (fun t : p ⟶ q => F.productMap t)
        (Bicategory.Strict.id_comp g)).trans
          (show F.productMap (𝟙 p) ≫ F.productMap g = F.productMap g from by
            rw [F.productMap_id, Bicategory.Strict.id_comp]).symm) :=
  F.productMapComp_id_left g hF

example (F : Gray.CubicalData A B C obj) (hF : Gray.IsCubical F) {p q : A × B} (f : p ⟶ q) :
    F.productMapComp f (𝟙 q) =
      eqToIso ((congrArg (fun t : p ⟶ q => F.productMap t)
        (Bicategory.Strict.comp_id f)).trans
          (show F.productMap f ≫ F.productMap (𝟙 q) = F.productMap f from by
            rw [F.productMap_id, Bicategory.Strict.comp_id]).symm) :=
  F.productMapComp_id_right f hF

example (F : Gray.CubicalData A B C obj) (hF : Gray.IsCubical F) {p q : A × B} (f : p ⟶ q) :
    F.productMap₂ (λ_ f).hom =
      (F.productMapComp (𝟙 p) f).hom ≫
        (F.productMapId p).hom ▷ F.productMap f ≫ (λ_ (F.productMap f)).hom :=
  F.productMap₂_left_unitor f hF

example (F : Gray.CubicalData A B C obj) (hF : Gray.IsCubical F) {p q : A × B} (f : p ⟶ q) :
    F.productMap₂ (ρ_ f).hom =
      (F.productMapComp f (𝟙 q)).hom ≫
        F.productMap f ◁ (F.productMapId q).hom ≫ (ρ_ (F.productMap f)).hom :=
  F.productMap₂_right_unitor f hF

/-- The two additivity axioms in native Iso form, at a composite in each axis. -/
example (F : Gray.CubicalData A B C obj) (hF : Gray.IsCubical F) {a₀ a₁ a₂ : A} {b₀ b₁ : B}
    (f : a₀ ⟶ a₁) (g : a₁ ⟶ a₂) (h : b₀ ⟶ b₁) :
    F.γ (f ≫ g) h =
      eqToIso (congrArg (fun m => (F.right a₀).map h ≫ m)
        (Gray.StrictFunctor.map_comp (F.left b₁) f g)) ≪≫
        (α_ ((F.right a₀).map h) ((F.left b₁).map f) ((F.left b₁).map g)).symm ≪≫
          whiskerRightIso (F.γ f h) ((F.left b₁).map g) ≪≫
            α_ ((F.left b₀).map f) ((F.right a₁).map h) ((F.left b₁).map g) ≪≫
              whiskerLeftIso ((F.left b₀).map f) (F.γ g h) ≪≫
                (α_ ((F.left b₀).map f) ((F.left b₀).map g) ((F.right a₂).map h)).symm ≪≫
                  (eqToIso (congrArg (fun m => m ≫ (F.right a₂).map h)
                    (Gray.StrictFunctor.map_comp (F.left b₀) f g))).symm :=
  F.gamma_comp_left_expansion f g h hF

example (F : Gray.CubicalData A B C obj) (hF : Gray.IsCubical F) {a₀ a₁ : A} {b₀ b₁ b₂ : B}
    (f : a₀ ⟶ a₁) (g : b₀ ⟶ b₁) (h : b₁ ⟶ b₂) :
    F.γ f (g ≫ h) =
      eqToIso (congrArg (fun m => m ≫ (F.left b₂).map f)
        (Gray.StrictFunctor.map_comp (F.right a₀) g h)) ≪≫
        α_ ((F.right a₀).map g) ((F.right a₀).map h) ((F.left b₂).map f) ≪≫
          whiskerLeftIso ((F.right a₀).map g) (F.γ f h) ≪≫
            (α_ ((F.right a₀).map g) ((F.left b₁).map f) ((F.right a₁).map h)).symm ≪≫
              whiskerRightIso (F.γ f g) ((F.right a₁).map h) ≪≫
                α_ ((F.left b₀).map f) ((F.right a₁).map g) ((F.right a₁).map h) ≪≫
                  (eqToIso (congrArg (fun m => (F.left b₀).map f ≫ m)
                    (Gray.StrictFunctor.map_comp (F.right a₁) g h))).symm :=
  F.gamma_comp_right_expansion f g h hF

end CartesianPseudofunctor

section FixedAxisInclusions

variable {A : Type uA} [Bicategory.{wA, vA} A] {B : Type uB} [Bicategory.{wB, vB} B]

/-- Both fixed-axis strict inclusions are reachable through the facade alone. -/
example [Bicategory.Strict B] (b : B) : StrictPseudofunctor A (A × B) :=
  Bicategory.Prod.sectLStrict b

example [Bicategory.Strict A] (a : A) : StrictPseudofunctor B (A × B) :=
  Bicategory.Prod.sectRStrict a

end FixedAxisInclusions

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  let entries : Array (Lean.Name × Array Lean.Name) := #[
    (`MathlibExt.CategoryTheory.Tricategory.Gray.StrictFunctor.Ext,
      #[`CategoryTheory.Gray.StrictFunctor.hext]),
    (`MathlibExt.CategoryTheory.Tricategory.Gray.StrictFunctor.OfStrictPseudofunctor,
      #[`CategoryTheory.Gray.StrictFunctor.ofStrictPseudofunctor,
        `CategoryTheory.Gray.StrictFunctor.ofStrictPseudofunctor_map,
        `CategoryTheory.Gray.StrictFunctor.ofStrictPseudofunctor_map₂,
        `CategoryTheory.Gray.StrictFunctor.ofStrictPseudofunctor_toPseudofunctor,
        `CategoryTheory.Gray.StrictFunctor.ofStrictPseudofunctor_toStrictPseudofunctor]),
    (`MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Additivity,
      #[`CategoryTheory.Gray.CubicalData.gamma_comp_left_expansion,
        `CategoryTheory.Gray.CubicalData.gamma_comp_right_expansion]),
    (`MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Comparison,
      #[`CategoryTheory.Gray.CubicalData.rectangleComparison]),
    (`MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.EqualityIso,
      #[`CategoryTheory.Gray.CubicalData.rectangleComparison_eqToIso]),
    (`MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.RectangleUnits,
      #[`CategoryTheory.Gray.CubicalData.rectangleComparison_units]),
    (`MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.ProductNaturality,
      #[`CategoryTheory.Gray.leftUnit_source_square,
        `CategoryTheory.Gray.rightUnit_source_square,
        `CategoryTheory.Gray.bThenA_source_eq,
        `CategoryTheory.Gray.aThenB_source_eq,
        `CategoryTheory.Gray.bThenA_source_naturality,
        `CategoryTheory.Gray.aThenB_source_naturality]),
    (`MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Pseudofunctor,
      #[`CategoryTheory.Gray.CubicalData.productMap,
        `CategoryTheory.Gray.CubicalData.productMap₂,
        `CategoryTheory.Gray.CubicalData.productMap₂_id,
        `CategoryTheory.Gray.CubicalData.productMap₂_comp,
        `CategoryTheory.Gray.CubicalData.productPrelax,
        `CategoryTheory.Gray.CubicalData.productMap_id,
        `CategoryTheory.Gray.CubicalData.productMapId,
        `CategoryTheory.Gray.CubicalData.axisMap_comp_eq,
        `CategoryTheory.Gray.CubicalData.axisMapCompIso,
        `CategoryTheory.Gray.CubicalData.productMap_comp_point_eq,
        `CategoryTheory.Gray.CubicalData.productMap_comp_eq,
        `CategoryTheory.Gray.CubicalData.productMapComp,
        `CategoryTheory.Gray.CubicalData.productMapComp_id_left,
        `CategoryTheory.Gray.CubicalData.productMapComp_id_right,
        `CategoryTheory.Gray.CubicalData.productMap₂_left_unitor,
        `CategoryTheory.Gray.CubicalData.productMap₂_right_unitor])]
  for (owner, names) in entries do
    let some idx := env.getModuleIdx? owner | throwError "Missing owning module {owner}"
    let bodies := env.constants.toList.filter (fun (name, _) =>
      env.getModuleIdxFor? name == some idx)
    for user in names do
      let some (name, info) := bodies.find? (fun (name, _) =>
        Lean.privateToUserName name == user) |
        throwError "Missing actual body {user} in {owner}"
      if info.type.hasSorry || info.isUnsafe || info.isPartial then
        throwError "Invalid actual type or safety {name}"
      match info with
      | .defnInfo d => if d.value.hasSorry then throwError "Sorry in value {name}"
      | .thmInfo t => if t.value.hasSorry then throwError "Sorry in proof {name}"
      | _ => throwError "Actual body unavailable {name}"
      for ax in (← Lean.collectAxioms name) do
        if ![``propext, ``Classical.choice, ``Quot.sound].contains ax then
          throwError "Nonstandard axiom {name}: {ax}"
    Lean.logInfo m!"{owner}: {names.size} actual bodies present, sorry-free, Std3 axioms"
