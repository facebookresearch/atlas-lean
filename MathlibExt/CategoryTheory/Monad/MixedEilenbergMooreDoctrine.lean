/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monad.MixedDistributiveLawBaseChange
public import MathlibExt.CategoryTheory.Monad.CoherentSliceIndexedDoctrine

/-!
# Mixed distributive laws as comonads in the bicategory of monads

For a bicategory `B`, a comonad in the bicategory `MonadBicat B` of monads in `B` (oplax functors
from the trivial bicategory to `MonadBicat B`, with oplax transformations and modifications) is a
monad `t` on an object `a` of `B` with an endomorphism `g` of `a`, a 2-cell `g ≫ t ⟶ t ≫ g`
compatible with the unit and multiplication of `t`, and a comonad structure on `g` whose counit
and comultiplication are modifications for that 2-cell. Forgetting the comonad is evaluation at
the unique object, `ComonadBicat.forget (MonadBicat B)`, and forgetting the monad is the
pseudofunctor `toCoEM B` to comonads in `B`; both have identity unitors and compositors.

For `B = Cat`, such a comonad evaluates to a monad `T`, a comonad `G` and a mixed distributive
law of `T` over `G`; an oplax transformation evaluates to a base change of mixed distributive
laws, and a modification to a compatible carrier transformation. Ordinary laws, base changes and
compatible transformations are recovered from their reconstructions (`law_ofLaw`,
`OneCell.baseChange_ofBaseChange`, `TwoCell.baseChange_ofBaseChange`). A pseudofunctor into these
comonads whose evaluated monad and comonad comparisons are invertible has algebra and coalgebra
semantics.

## References

* J. Power and H. Watanabe, *Combining a monad and a comonad*, Theoret. Comput. Sci. 280 (2002),
  137–162.
* R. Street, *The formal theory of monads*, J. Pure Appl. Algebra 2 (1972), 149–168.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory

open Category Bicategory

universe w₀ v₀ u₀ v u

open Bicategory.LaxTrans (MonadBicat)
open Bicategory.OplaxTrans (ComonadBicat)

namespace MixedEMDoctrine

open scoped Bicategory.LaxTrans.MonadBicat Lax.LaxTrans Lax.LaxTrans.LaxFunctor
open scoped Bicategory.OplaxTrans.ComonadBicat Oplax.OplaxTrans Oplax.OplaxTrans.OplaxFunctor

variable (B : Type u₀) [Bicategory.{w₀, v₀} B]

/-- The comonad in `B` underlying a comonad `X` in `MonadBicat B`: the oplax functor with value
`(X.toPrelaxFunctor.obj a).obj ⋆`, arrow map `(X.map f).app ⋆`, 2-cell map
`(X.map₂ η).as.app ⋆`, unity map `(X.mapId a).as.app ⋆` and composition map
`(X.mapComp f g).as.app ⋆`. -/
def comonadOf (X : ComonadBicat (MonadBicat B)) : ComonadBicat B :=
  { obj := fun a => (X.toPrelaxFunctor.obj a).obj ⟨⟨PUnit.unit⟩⟩
    map := fun f => (X.map f).app ⟨⟨PUnit.unit⟩⟩
    map₂ := fun η => (X.map₂ η).as.app ⟨⟨PUnit.unit⟩⟩
    map₂_id := fun f => congrArg (fun Γ => Γ.as.app ⟨⟨PUnit.unit⟩⟩) (X.map₂_id f)
    map₂_comp := fun η θ =>
      congrArg (fun Γ => Γ.as.app ⟨⟨PUnit.unit⟩⟩) (X.map₂_comp η θ)
    mapId := fun a => (X.mapId a).as.app ⟨⟨PUnit.unit⟩⟩
    mapComp := fun f g => (X.mapComp f g).as.app ⟨⟨PUnit.unit⟩⟩
    mapComp_naturality_left := by
      intro a b c f f' η g
      exact congrArg (fun Γ => Γ.as.app ⟨⟨PUnit.unit⟩⟩) (X.mapComp_naturality_left η g)
    mapComp_naturality_right := by
      intro a b c f g g' η
      exact congrArg (fun Γ => Γ.as.app ⟨⟨PUnit.unit⟩⟩) (X.mapComp_naturality_right f η)
    map₂_associator := by
      intro a b c d f g h
      exact congrArg (fun Γ => Γ.as.app ⟨⟨PUnit.unit⟩⟩) (X.map₂_associator f g h)
    map₂_leftUnitor := by
      intro a b f
      exact congrArg (fun Γ => Γ.as.app ⟨⟨PUnit.unit⟩⟩) (X.map₂_leftUnitor f)
    map₂_rightUnitor := by
      intro a b f
      exact congrArg (fun Γ => Γ.as.app ⟨⟨PUnit.unit⟩⟩) (X.map₂_rightUnitor f) }

/-- The oplax transformation of underlying comonads in `B` given by an oplax transformation `M`
of comonads in `MonadBicat B`: component `(M.app a).app ⋆` and naturality
`(M.naturality f).as.app ⋆`. -/
def comonadMap {X Y : ComonadBicat (MonadBicat B)} (M : X ⟶ Y) :
    comonadOf B X ⟶ comonadOf B Y :=
  { app := fun a => (M.app a).app ⟨⟨PUnit.unit⟩⟩
    naturality := fun f => (M.naturality f).as.app ⟨⟨PUnit.unit⟩⟩
    naturality_naturality := by
      intro a b f g η
      exact congrArg (fun Γ => Γ.as.app ⟨⟨PUnit.unit⟩⟩) (M.naturality_naturality η)
    naturality_id := by
      intro a
      exact congrArg (fun Γ => Γ.as.app ⟨⟨PUnit.unit⟩⟩) (M.naturality_id a)
    naturality_comp := by
      intro a b c f g
      exact congrArg (fun Γ => Γ.as.app ⟨⟨PUnit.unit⟩⟩) (M.naturality_comp f g) }

/-- Forget the monad of a comonad in `MonadBicat B`: `X ↦ comonadOf B X`, `M ↦ comonadMap B M`,
and a modification goes to its components at `⋆`. Its identity and composition isomorphisms are
identities. -/
def toCoEM : Pseudofunctor (ComonadBicat (MonadBicat B)) (ComonadBicat B) where
  obj := comonadOf B
  map := comonadMap B
  map₂ Γ :=
    { as :=
        { app := fun a => (Γ.as.app a).as.app ⟨⟨PUnit.unit⟩⟩
          naturality := by
            intro a b f
            exact congrArg (fun Θ => Θ.as.app ⟨⟨PUnit.unit⟩⟩) (Γ.as.naturality f) } }
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by
    intro X Y Z f g h η
    apply Oplax.OplaxTrans.homCategory.ext
    intro a
    change (f.app a).app _ ◁ (η.as.app a).as.app _ =
      𝟙 _ ≫ (f.app a).app _ ◁ (η.as.app a).as.app _ ≫ 𝟙 _
    simp
  map₂_whisker_right := by
    intro X Y Z f g η h
    apply Oplax.OplaxTrans.homCategory.ext
    intro a
    change (η.as.app a).as.app _ ▷ (h.app a).app _ =
      𝟙 _ ≫ (η.as.app a).as.app _ ▷ (h.app a).app _ ≫ 𝟙 _
    simp
  map₂_associator := by
    intros
    apply Oplax.OplaxTrans.homCategory.ext
    intro a
    change (α_ _ _ _).hom = 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
    simp
  map₂_left_unitor := by
    intros
    apply Oplax.OplaxTrans.homCategory.ext
    intro a
    change (λ_ _).hom = 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ (λ_ _).hom
    simp
  map₂_right_unitor := by
    intros
    apply Oplax.OplaxTrans.homCategory.ext
    intro a
    change (ρ_ _).hom = 𝟙 _ ≫ _ ◁ 𝟙 _ ≫ (ρ_ _).hom
    simp

/-- The monad in `B` underlying a comonad `X` in `MonadBicat B`: its value at the unique object. -/
abbrev monadOf (X : ComonadBicat (MonadBicat B)) : MonadBicat B :=
  X.toPrelaxFunctor.obj ⟨⟨PUnit.unit⟩⟩

/-- The endomorphism of `monadOf B X` underlying a comonad `X` in `MonadBicat B`: the lax
transformation `X.map (𝟙 _)`. -/
abbrev homOf (X : ComonadBicat (MonadBicat B)) : monadOf B X ⟶ monadOf B X :=
  X.map (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})))

/-- The carrier of a comonad in `MonadBicat B`: forgetting the comonad and then the monad, by
evaluation at the unique objects. -/
def carrier : Pseudofunctor (ComonadBicat (MonadBicat B)) B :=
  (ComonadBicat.forget (MonadBicat B)).comp (MonadBicat.forget B)

section Cat

/-- The comonad of a comonad `X` in `MonadBicat Cat`, on the carrier category of the monad
`monadOf Cat X`: endofunctor the component of `X.map (𝟙 _)`, counit the component of `X.mapId`,
and comultiplication the component of `X.mapComp (𝟙 _) (𝟙 _)`; these are the comonad of
`comonadOf Cat X`. -/
def comonad (X : ComonadBicat (MonadBicat Cat.{v, u})) :
    CategoryTheory.Comonad (MonadBicat.carrier (monadOf Cat.{v, u} X)) where
  toFunctor := ((homOf Cat.{v, u} X).app ⟨⟨PUnit.unit⟩⟩).toFunctor
  «ε» := ((X.mapId ⟨⟨PUnit.unit⟩⟩).as.app ⟨⟨PUnit.unit⟩⟩).toNatTrans
  δ := ((X.mapComp (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1}))) (𝟙 _)).as.app
    ⟨⟨PUnit.unit⟩⟩).toNatTrans
  coassoc A := (comonadOf Cat.{v, u} X).comonad.coassoc A
  left_counit A := (comonadOf Cat.{v, u} X).comonad.left_counit A
  right_counit A := (comonadOf Cat.{v, u} X).comonad.right_counit A

/-- The mixed distributive law of a comonad `X` in `MonadBicat Cat`, of the monad
`T = MonadBicat.monad (monadOf Cat X)` over `G = comonad X`: the evaluated naturality
`Λ : G ⋙ T ⟶ T ⋙ G` of the lax transformation `X.map (𝟙 _)`. -/
def law (X : ComonadBicat (MonadBicat Cat.{v, u})) :
    MixedDistributiveLaw (MonadBicat.monad (monadOf Cat.{v, u} X)) (comonad X) where
  toNatTrans := (Monad.EMDoctrine.OneCell.baseChange (homOf Cat.{v, u} X)).comparison
  app_η := (Monad.EMDoctrine.OneCell.baseChange (homOf Cat.{v, u} X)).unit_app
  app_μ := (Monad.EMDoctrine.OneCell.baseChange (homOf Cat.{v, u} X)).multiplication_app
  app_ε A := by
    have h := (Monad.EMDoctrine.TwoCell.baseChange (X.mapId ⟨⟨PUnit.unit⟩⟩)).compatibility_app A
    change _ ≫ (𝟙 _ ≫ 𝟙 _) = _ at h
    rw [Category.id_comp, Category.comp_id] at h
    exact h.symm
  app_δ A := by
    have h := (Monad.EMDoctrine.TwoCell.baseChange (X.mapComp
      (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1}))) (𝟙 _))).compatibility_app A
    change _ ≫ (𝟙 _ ≫ (Monad.EMDoctrine.OneCell.baseChange (homOf Cat.{v, u} X)).comparison.app _ ≫
      𝟙 _ ≫ (Monad.EMDoctrine.OneCell.carrier (homOf Cat.{v, u} X)).map
        ((Monad.EMDoctrine.OneCell.baseChange (homOf Cat.{v, u} X)).comparison.app A) ≫
          𝟙 _) = _ at h
    simp only [Category.id_comp, Category.comp_id] at h
    exact h.symm

private theorem mixed_law_app_of {D : Type u} [Category.{v} D] {P Q R S P' P'' : D}
    (x : P ⟶ Q) (a : Q ⟶ R) (b : R ⟶ S) (c : P ⟶ P') (d : P' ⟶ P'') (e : P'' ⟶ S)
    (h : x ≫ (𝟙 Q ≫ a ≫ 𝟙 R ≫ b ≫ 𝟙 S) = (𝟙 P ≫ c ≫ 𝟙 P' ≫ d ≫ 𝟙 P'') ≫ e) :
    x ≫ a ≫ b = c ≫ d ≫ e := by
  simpa using h

private theorem mixed_law_app_to {D : Type u} [Category.{v} D] {P Q R S P' P'' : D}
    (x : P ⟶ Q) (a : Q ⟶ R) (b : R ⟶ S) (c : P ⟶ P') (d : P' ⟶ P'') (e : P'' ⟶ S)
    (h : x ≫ a ≫ b = c ≫ d ≫ e) :
    x ≫ (𝟙 Q ≫ a ≫ 𝟙 R ≫ b ≫ 𝟙 S) = (𝟙 P ≫ c ≫ 𝟙 P' ≫ d ≫ 𝟙 P'') ≫ e := by
  simpa using h

private theorem comp_two_ids {D : Type u} [Category.{v} D] {P Q R : D}
    (a : P ⟶ Q) (b : P ⟶ R) (c : R ⟶ Q) (h : b ≫ c = a) : a ≫ 𝟙 Q ≫ 𝟙 Q = b ≫ c := by
  simp [h]

private theorem comp_three_ids {D : Type u} [Category.{v} D] {P Q R S U : D}
    (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ S) (d : P ⟶ U) (e : U ⟶ S)
    (h : d ≫ e = a ≫ b ≫ c) : a ≫ (𝟙 Q ≫ b ≫ 𝟙 R ≫ c ≫ 𝟙 S) = d ≫ e := by
  simp [h]

private theorem id_comp_eq_comp {D : Type u} [Category.{v} D] {P Q : D} (f : P ⟶ Q)
    (g : Q ⟶ Q) (hg : g = 𝟙 Q) : 𝟙 P ≫ f = f ≫ g := by
  simp [hg]

private theorem comp_eq_comp_id {D : Type u} [Category.{v} D] {P Q : D} (f : P ⟶ Q)
    (g : P ⟶ P) (hg : g = 𝟙 P) : g ≫ f = f ≫ 𝟙 Q := by
  simp [hg]

private theorem id_comp_comp_eq {D : Type u} [Category.{v} D] {P Q R : D} (a : P ⟶ Q)
    (b c : Q ⟶ R) (h : a ≫ c = a ≫ b) : 𝟙 P ≫ a ≫ b = a ≫ c ≫ 𝟙 R := by
  simp [h]

private theorem id_eq_comp_comp {D : Type u} [Category.{v} D] {P Q : D} (a : P ⟶ Q)
    (b : Q ⟶ P) (h : a ≫ b = 𝟙 P) : 𝟙 P = a ≫ b ≫ 𝟙 P := by
  simp [h]

private theorem eq_comp_two_ids {D : Type u} [Category.{v} D] {P Q : D} (x y : P ⟶ Q)
    (h : x = y) : x = y ≫ 𝟙 Q ≫ 𝟙 Q := by
  simp [h]

private theorem eq_comp_with_ids {D : Type u} [Category.{v} D] {P Q R S : D}
    (x : P ⟶ S) (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ S) (h : x = a ≫ b ≫ c) :
    x = a ≫ 𝟙 Q ≫ b ≫ 𝟙 R ≫ c ≫ 𝟙 S := by
  simp [h]

namespace OneCell

/-- The carrier functor of an oplax transformation `M` between comonads in `MonadBicat Cat`: the
carrier of its component `M.app ⋆`. -/
abbrev carrier {X Y : ComonadBicat (MonadBicat Cat.{v, u})} (M : X ⟶ Y) :
    MonadBicat.carrier (monadOf Cat.{v, u} X) ⥤ MonadBicat.carrier (monadOf Cat.{v, u} Y) :=
  Monad.EMDoctrine.OneCell.carrier (M.app ⟨⟨PUnit.unit⟩⟩)

/-- Evaluation of an oplax transformation `M` gives a base change of mixed distributive laws along
its carrier `F`: the monad comparison `σ` of its component `M.app ⋆` and the comonad comparison
`λ` of its naturality, which satisfy `S(λ_A) ≫ Λ'_(F A) ≫ H(σ_A) = σ_(G A) ≫ F(Λ_A) ≫ λ_(T A)`.
-/
def baseChange {X Y : ComonadBicat (MonadBicat Cat.{v, u})} (M : X ⟶ Y) :
    (law X).BaseChange (law Y) (carrier M) where
  monadBaseChange := Monad.EMDoctrine.OneCell.baseChange (M.app ⟨⟨PUnit.unit⟩⟩)
  comonadBaseChange := Comonad.CoEMDoctrine.OneCell.baseChange (comonadMap Cat.{v, u} M)
  law_app A := by
    exact mixed_law_app_of _ _ _ _ _ _ ((Monad.EMDoctrine.TwoCell.baseChange (M.naturality
      (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1}))))).compatibility_app A)

end OneCell

namespace TwoCell

/-- Evaluation of a modification `Γ` gives a compatible carrier transformation between the
evaluated base changes, with carrier the component of `Γ.as.app ⋆`. -/
def baseChange {X Y : ComonadBicat (MonadBicat Cat.{v, u})} {M N : X ⟶ Y} (Γ : M ⟶ N) :
    MixedDistributiveLaw.BaseChange.TwoCell (OneCell.baseChange M) (OneCell.baseChange N) where
  carrier := Monad.EMDoctrine.TwoCell.carrier (Γ.as.app ⟨⟨PUnit.unit⟩⟩)
  monad_app := (Monad.EMDoctrine.TwoCell.baseChange (Γ.as.app ⟨⟨PUnit.unit⟩⟩)).compatibility_app
  comonad_app :=
    (Comonad.CoEMDoctrine.TwoCell.baseChange ((toCoEM Cat.{v, u}).map₂ Γ)).compatibility_app

end TwoCell

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
variable {T : Monad C} {G : CategoryTheory.Comonad C} {S : Monad D} {H : CategoryTheory.Comonad D}

/-- An ordinary mixed distributive law `Λ` of `T` over `G` on `C` as a comonad in
`MonadBicat Cat`: the oplax functor with value `MonadBicat.ofMonad C T`, arrow map the lax
transformation with component `G` and naturality `Λ`, identity 2-cell maps, unity map the
modification with component `ε` and composition map the modification with component `δ`. -/
def ofLaw (Λ : MixedDistributiveLaw T G) : ComonadBicat (MonadBicat Cat.{v, u}) where
  obj _ := MonadBicat.ofMonad C T
  map _ := Monad.EMDoctrine.OneCell.ofBaseChange Λ.toEMBaseChange
  map₂ _ := 𝟙 _
  map₂_id _ := rfl
  map₂_comp _ _ := (Category.comp_id _).symm
  mapId _ :=
    { as :=
        { app _ := G.ε.toCatHom₂
          naturality _ := by
            apply Cat.Hom₂.ext
            ext A
            exact comp_two_ids _ _ _ (Λ.app_ε A) } }
  mapComp _ _ :=
    { as :=
        { app _ := G.δ.toCatHom₂
          naturality _ := by
            apply Cat.Hom₂.ext
            ext A
            exact comp_three_ids _ _ _ _ _ (Λ.app_δ A) } }
  mapComp_naturality_left := by
    intros
    apply Lax.LaxTrans.homCategory.ext
    intro
    apply Cat.Hom₂.ext
    ext A
    exact id_comp_eq_comp _ _ (G.map_id _)
  mapComp_naturality_right := by
    intros
    apply Lax.LaxTrans.homCategory.ext
    intro
    apply Cat.Hom₂.ext
    ext A
    exact id_comp_eq_comp _ _ rfl
  map₂_associator := by
    intros
    apply Lax.LaxTrans.homCategory.ext
    intro
    apply Cat.Hom₂.ext
    ext A
    exact id_comp_comp_eq _ _ _ (G.coassoc A)
  map₂_leftUnitor := by
    intros
    apply Lax.LaxTrans.homCategory.ext
    intro
    apply Cat.Hom₂.ext
    ext A
    exact id_eq_comp_comp _ _ (G.right_counit A)
  map₂_rightUnitor := by
    intros
    apply Lax.LaxTrans.homCategory.ext
    intro
    apply Cat.Hom₂.ext
    ext A
    exact id_eq_comp_comp _ _ (G.left_counit A)

/-- Evaluation of the comonad constructed from `Λ` recovers `Λ`. -/
theorem law_ofLaw (Λ : MixedDistributiveLaw T G) : law (ofLaw Λ) = Λ := rfl

/-- An ordinary base change of mixed distributive laws gives an oplax transformation between
the corresponding comonads in `MonadBicat Cat`, with component the lax transformation of its monad
comparison `σ` and naturality the modification with component its comonad comparison `λ`. -/
def OneCell.ofBaseChange {F : C ⥤ D} {Λ : MixedDistributiveLaw T G}
    {Λ' : MixedDistributiveLaw S H} (M : Λ.BaseChange Λ' F) : ofLaw Λ ⟶ ofLaw Λ' where
  app _ := Monad.EMDoctrine.OneCell.ofBaseChange M.monadBaseChange
  naturality _ :=
    { as :=
        { app _ := M.comonadBaseChange.comparison.toCatHom₂
          naturality _ := by
            apply Cat.Hom₂.ext
            ext A
            exact mixed_law_app_to _ _ _ _ _ _ (M.law_app A) } }
  naturality_naturality := by
    intros
    apply Lax.LaxTrans.homCategory.ext
    intro
    apply Cat.Hom₂.ext
    ext A
    exact comp_eq_comp_id _ _ (F.map_id _)
  naturality_id := by
    intros
    apply Lax.LaxTrans.homCategory.ext
    intro
    apply Cat.Hom₂.ext
    ext A
    exact eq_comp_two_ids _ _ (M.comonadBaseChange.counit_app A)
  naturality_comp := by
    intros
    apply Lax.LaxTrans.homCategory.ext
    intro
    apply Cat.Hom₂.ext
    ext A
    exact eq_comp_with_ids _ _ _ _ (M.comonadBaseChange.comultiplication_app A)

/-- Evaluation of the oplax transformation constructed from a base change `M` recovers `M`. -/
theorem OneCell.baseChange_ofBaseChange {F : C ⥤ D} {Λ : MixedDistributiveLaw T G}
    {Λ' : MixedDistributiveLaw S H} (M : Λ.BaseChange Λ' F) :
    OneCell.baseChange (OneCell.ofBaseChange M) = M := rfl

/-- An ordinary compatible carrier transformation gives a modification between the corresponding
oplax transformations, with component the modification of its carrier transformation. -/
def TwoCell.ofBaseChange {F Q : C ⥤ D} {Λ : MixedDistributiveLaw T G}
    {Λ' : MixedDistributiveLaw S H} {M : Λ.BaseChange Λ' F} {N : Λ.BaseChange Λ' Q}
    (α : MixedDistributiveLaw.BaseChange.TwoCell M N) :
    OneCell.ofBaseChange M ⟶ OneCell.ofBaseChange N where
  as :=
    { app _ := Monad.EMDoctrine.TwoCell.ofBaseChange α.toEM
      naturality := by
        intros
        apply Lax.LaxTrans.homCategory.ext
        intro
        apply Cat.Hom₂.ext
        ext A
        exact (α.comonad_app A).symm }

/-- Evaluation of the modification constructed from a compatible carrier transformation `α`
recovers `α`; in particular its carrier is `α.carrier`. -/
theorem TwoCell.baseChange_ofBaseChange {F Q : C ⥤ D} {Λ : MixedDistributiveLaw T G}
    {Λ' : MixedDistributiveLaw S H} {M : Λ.BaseChange Λ' F} {N : Λ.BaseChange Λ' Q}
    (α : MixedDistributiveLaw.BaseChange.TwoCell M N) :
    TwoCell.baseChange (TwoCell.ofBaseChange α) = α := rfl

/-- An indexed family of mixed distributive laws is a pseudofunctor from a bicategory `B` to
comonads in `MonadBicat Cat` whose evaluated monad comparisons `σ` and comonad comparisons `λ`
are invertible. -/
structure IndexedMixedFamily (B : Type u₀) [Bicategory.{w₀, v₀} B] where
  /-- The pseudofunctor of mixed distributive laws. -/
  toPseudofunctor : Pseudofunctor B (ComonadBicat (MonadBicat Cat.{v, u}))
  /-- Invertibility of each evaluated monad comparison. -/
  monadComparison_isIso : ∀ {X Y : B} (f : X ⟶ Y),
    IsIso (OneCell.baseChange (toPseudofunctor.map f)).monadBaseChange.comparison
  /-- Invertibility of each evaluated comonad comparison. -/
  comonadComparison_isIso : ∀ {X Y : B} (f : X ⟶ Y),
    IsIso (OneCell.baseChange (toPseudofunctor.map f)).comonadBaseChange.comparison

namespace IndexedMixedFamily

variable {B : Type u₀} [Bicategory.{w₀, v₀} B]

/-- The indexed family of monads of an indexed family of mixed distributive laws: its
pseudofunctor followed by forgetting the comonad. -/
def toIndexedMonadFamily (D : IndexedMixedFamily.{w₀, v₀, u₀, v, u} B) :
    Monad.EMDoctrine.IndexedMonadFamily.{w₀, v₀, u₀, v, u} B where
  toPseudofunctor := D.toPseudofunctor.comp (ComonadBicat.forget (MonadBicat Cat.{v, u}))
  comparison_isIso := D.monadComparison_isIso

/-- The indexed family of comonads of an indexed family of mixed distributive laws: its
pseudofunctor followed by `toCoEM Cat`, which forgets the monad. -/
def toIndexedComonadFamily (D : IndexedMixedFamily.{w₀, v₀, u₀, v, u} B) :
    Comonad.CoEMDoctrine.IndexedComonadFamily.{w₀, v₀, u₀, v, u} B where
  toPseudofunctor := D.toPseudofunctor.comp (toCoEM Cat.{v, u})
  comparison_isIso := D.comonadComparison_isIso

/-- The algebra semantics of an indexed family of mixed distributive laws: the algebra semantics
of its indexed family of monads. -/
def algebraSemantics (D : IndexedMixedFamily.{w₀, v₀, u₀, v, u} B) :
    Pseudofunctor B Cat.{v, max v u} :=
  Monad.EMDoctrine.algebraSemantics D.toIndexedMonadFamily.toPseudofunctor

/-- The coalgebra semantics of an indexed family of mixed distributive laws: the coalgebra
semantics of its indexed family of comonads. -/
def coalgebraSemantics (D : IndexedMixedFamily.{w₀, v₀, u₀, v, u} B) :
    Pseudofunctor B Cat.{v, max v u} :=
  Comonad.CoEMDoctrine.coalgebraSemantics D.toIndexedComonadFamily.toPseudofunctor

end IndexedMixedFamily

end Cat

end MixedEMDoctrine

end CategoryTheory
