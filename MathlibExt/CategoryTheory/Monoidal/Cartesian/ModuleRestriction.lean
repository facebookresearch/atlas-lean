/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModulePreadditive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Restriction of scalars for internal modules

For a braided Cartesian category and internal rings `R,S,T`, an internal ring morphism
`f : R ⟶ S` induces `restrictScalars f`, sending an `S`-module `M` to an `R`-module with carrier
`M.X` and action `(f ▷ M.X) ≫ γ[S,M.X]`. It sends a linear map
`q` to the same ambient arrow `q.hom`, and is additive. At every parameter object `A`, the
restricted action is `r • x = (r ≫ f) • x`.

The identity comparison is `restrictScalars (𝟙 R) ≅ 𝟭 (ModuleObjCat R)`. For composable
`f : R ⟶ S` and `g : S ⟶ T`, the composition comparison is
`restrictScalars (f ≫ g) ≅ restrictScalars g ⋙ restrictScalars f`. Both directions of every
component have carrier `𝟙 M.X`; their inverse and naturality equations are proved.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj MonoidalCategory RingObj ModuleObj

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

omit [BraidedCategory C] in
/-- For every parameter object `A`, restriction of the monoid action along `f` satisfies
`r • x = (r ≫ f) • x`. This uses only a Cartesian category and actual monoid actions. -/
lemma Mod.scalarRestriction_point_smul {R S M : C} [MonObj R] [MonObj S]
    (f : R ⟶ S) [IsMonHom f] [ModObj S M] {A : C} (r : A ⟶ R) (x : A ⟶ M) :
    letI := Mod.scalarRestriction f M
    r • x = (r ≫ f) • x := by
  let := Mod.scalarRestriction f M
  change lift r x ≫ ((f ▷ M) ≫ γ[S, M]) = lift (r ≫ f) x ≫ γ[S, M]
  rw [← Category.assoc, lift_whiskerRight]

namespace ModuleObj

/-- In a braided Cartesian category, an internal ring map `f : R ⟶ S` restricts an `S`-module
`M` to an `R`-module. Its additive group is unchanged and its scalar arrow is
`(f ▷ M) ≫ γ[S,M]`; for every parameter object the action is `r • x = (r ≫ f) • x`.
The action is unital and associative and distributes over addition of vectors and of scalars. -/
@[reducible]
def scalarRestriction {R S : C} [RingObj R] [RingObj S]
    (f : R ⟶ S) [IsRingHom f] (M : C) [ModuleObj S M] : ModuleObj R M :=
  letI := Mod.scalarRestriction f M
  { toAddGrpObj := (inferInstance : ModuleObj S M).toAddGrpObj
    toIsCommAddMonObj := (inferInstance : ModuleObj S M).toIsCommAddMonObj
    toModObj := inferInstance
    smul_add := by
      apply (smul_add_iff R M).mpr
      intro A r x y
      simp only [Mod.scalarRestriction_point_smul]
      exact _root_.smul_add (r ≫ f) x y
    add_smul := by
      apply (add_smul_iff R M).mpr
      intro A r s x
      simp only [Mod.scalarRestriction_point_smul, AddMonObj.add_comp]
      exact _root_.add_smul (r ≫ f) (s ≫ f) x }

/-- In a braided Cartesian category, if `f : R ⟶ S` is an internal ring map and
`g : M ⟶ N` preserves addition, zero and the `S`-action, the same carrier arrow preserves
addition, zero and the `R`-action on the modules obtained by restriction along `f`. -/
lemma scalarRestriction_hom {R S M N : C} [RingObj R] [RingObj S]
    (f : R ⟶ S) [IsRingHom f] [ModuleObj S M] [ModuleObj S N]
    (g : M ⟶ N) [IsModuleObjHom S g] :
    letI := scalarRestriction f M
    letI := scalarRestriction f N
    IsModuleObjHom R g := by
  have hg : IsAddMonHom g := inferInstance
  let := scalarRestriction f M
  let := scalarRestriction f N
  exact
    { toIsAddMonHom := hg
      toIsModHom := Mod.scalarRestriction_hom f M N g }

end ModuleObj

namespace ModuleObjCat

variable {R S T : C} [RingObj R] [RingObj S] [RingObj T]

/-- In a braided Cartesian category, an internal ring map `f : R ⟶ S` gives the additive functor
`ModuleObjCat S ⥤ ModuleObjCat R`: it sends `M` to carrier `M.X` with unchanged additive group
and action `(f ▷ M.X) ≫ γ[S,M.X]`, and sends each linear map `q` to carrier `q.hom`.
Identity and composition of linear maps are preserved. -/
@[simps]
def restrictScalars (f : R ⟶ S) [IsRingHom f] : ModuleObjCat S ⥤ ModuleObjCat R where
  obj M := { X := M.X, moduleObj := ModuleObj.scalarRestriction f M.X }
  map {M N} g :=
    { hom := g.hom
      isModuleObjHom := ModuleObj.scalarRestriction_hom f g.hom }

/-- In a braided Cartesian category, for an internal ring map `f : R ⟶ S` and internal
`S`-module `M`, the restricted action arrow is `(f ▷ M.X) ≫ γ[S,M.X]`. -/
@[simp]
lemma restrictScalars_obj_smul (f : R ⟶ S) [IsRingHom f] (M : ModuleObjCat S) :
    γ[R, ((restrictScalars f).obj M).X] = (f ▷ M.X) ≫ γ[S, M.X] := rfl

/-- In a braided Cartesian category, for an internal ring map `f : R ⟶ S`, restriction preserves
addition of internal linear maps: `restrictScalars f` sends `p + q` to the sum of their images. -/
instance restrictScalars_additive (f : R ⟶ S) [IsRingHom f] :
    (restrictScalars f).Additive where
  map_add := by
    intro M N p q
    exact hom_ext rfl

/-- In a braided Cartesian category with internal ring `R`, the natural isomorphism
`restrictScalars (𝟙 R) ≅ 𝟭 (ModuleObjCat R)` has carrier `𝟙 M.X` in both directions.
At every module `M` both composites are identities; for every linear map `q : M ⟶ N` the
forward components satisfy `restrictScalars (𝟙 R).map q ≫ η_N = η_M ≫ q`, and the inverse
components satisfy the reverse naturality equation. -/
def restrictScalarsIdIso (R : C) [RingObj R] :
    restrictScalars (𝟙 R) ≅ 𝟭 (ModuleObjCat R) :=
  NatIso.ofComponents (F := restrictScalars (𝟙 R)) (G := 𝟭 (ModuleObjCat R))
    (fun M ↦
      { hom :=
          { hom := 𝟙 M.X
            isModuleObjHom :=
              { toIsAddMonHom :=
                  { zero_hom := by
                      change ζ[M.X] ≫ 𝟙 M.X = ζ[M.X]
                      simp
                    add_hom := by
                      change σ[M.X] ≫ 𝟙 M.X = (𝟙 M.X ⊗ₘ 𝟙 M.X) ≫ σ[M.X]
                      simp }
                toIsModHom :=
                  { smul_hom := by
                      change ((𝟙 R ▷ M.X) ≫ γ[R, M.X]) ≫ 𝟙 M.X =
                        (R ◁ 𝟙 M.X) ≫ γ[R, M.X]
                      simp } } }
        inv :=
          { hom := 𝟙 M.X
            isModuleObjHom :=
              { toIsAddMonHom :=
                  { zero_hom := by
                      change ζ[M.X] ≫ 𝟙 M.X = ζ[M.X]
                      simp
                    add_hom := by
                      change σ[M.X] ≫ 𝟙 M.X = (𝟙 M.X ⊗ₘ 𝟙 M.X) ≫ σ[M.X]
                      simp }
                toIsModHom :=
                  { smul_hom := by
                      change γ[R, M.X] ≫ 𝟙 M.X =
                        (R ◁ 𝟙 M.X) ≫ (𝟙 R ▷ M.X) ≫ γ[R, M.X]
                      simp } } }
        hom_inv_id := hom_ext (by
          change 𝟙 M.X ≫ 𝟙 M.X = 𝟙 M.X
          simp)
        inv_hom_id := hom_ext (by
          change 𝟙 M.X ≫ 𝟙 M.X = 𝟙 M.X
          simp) })
    (by
      intro M N g
      apply hom_ext
      change g.hom ≫ 𝟙 N.X = 𝟙 M.X ≫ g.hom
      simp)

/-- For an internal ring `R` and `R`-module `M` in a braided Cartesian category, the forward
identity-restriction component has carrier `𝟙 M.X`. -/
@[simp]
lemma restrictScalarsIdIso_hom_app_hom (R : C) [RingObj R] (M : ModuleObjCat R) :
    ((restrictScalarsIdIso R).hom.app M).hom = 𝟙 M.X := rfl

/-- For an internal ring `R` and `R`-module `M` in a braided Cartesian category, the inverse
identity-restriction component has carrier `𝟙 M.X`. -/
@[simp]
lemma restrictScalarsIdIso_inv_app_hom (R : C) [RingObj R] (M : ModuleObjCat R) :
    ((restrictScalarsIdIso R).inv.app M).hom = 𝟙 M.X := rfl

/-- In a braided Cartesian category, for composable internal ring maps `f : R ⟶ S` and
`g : S ⟶ T`, the natural isomorphism
`restrictScalars (f ≫ g) ≅ restrictScalars g ⋙ restrictScalars f` has carrier `𝟙 M.X` in both
directions. Each component's composites are identities. For `q : M ⟶ N` the forward components
satisfy `restrictScalars (f ≫ g).map q ≫ η_N = η_M ≫
(restrictScalars g ⋙ restrictScalars f).map q`, and the inverse components satisfy the reverse
naturality equation. -/
def restrictScalarsCompIso (f : R ⟶ S) (g : S ⟶ T) [IsRingHom f] [IsRingHom g] :
    restrictScalars (f ≫ g) ≅ restrictScalars g ⋙ restrictScalars f :=
  NatIso.ofComponents (F := restrictScalars (f ≫ g))
    (G := restrictScalars g ⋙ restrictScalars f)
    (fun M ↦
      { hom :=
          { hom := 𝟙 M.X
            isModuleObjHom :=
              { toIsAddMonHom :=
                  { zero_hom := by
                      change ζ[M.X] ≫ 𝟙 M.X = ζ[M.X]
                      simp
                    add_hom := by
                      change σ[M.X] ≫ 𝟙 M.X = (𝟙 M.X ⊗ₘ 𝟙 M.X) ≫ σ[M.X]
                      simp }
                toIsModHom :=
                  { smul_hom := by
                      change (((f ≫ g) ▷ M.X) ≫ γ[T, M.X]) ≫ 𝟙 M.X =
                        (R ◁ 𝟙 M.X) ≫ (f ▷ M.X) ≫ (g ▷ M.X) ≫ γ[T, M.X]
                      simp } } }
        inv :=
          { hom := 𝟙 M.X
            isModuleObjHom :=
              { toIsAddMonHom :=
                  { zero_hom := by
                      change ζ[M.X] ≫ 𝟙 M.X = ζ[M.X]
                      simp
                    add_hom := by
                      change σ[M.X] ≫ 𝟙 M.X = (𝟙 M.X ⊗ₘ 𝟙 M.X) ≫ σ[M.X]
                      simp }
                toIsModHom :=
                  { smul_hom := by
                      change ((f ▷ M.X) ≫ (g ▷ M.X) ≫ γ[T, M.X]) ≫ 𝟙 M.X =
                        (R ◁ 𝟙 M.X) ≫ ((f ≫ g) ▷ M.X) ≫ γ[T, M.X]
                      simp } } }
        hom_inv_id := hom_ext (by
          change 𝟙 M.X ≫ 𝟙 M.X = 𝟙 M.X
          simp)
        inv_hom_id := hom_ext (by
          change 𝟙 M.X ≫ 𝟙 M.X = 𝟙 M.X
          simp) })
    (by
      intro M N q
      apply hom_ext
      change q.hom ≫ 𝟙 N.X = 𝟙 M.X ≫ q.hom
      simp)

/-- For internal ring maps `f : R ⟶ S`, `g : S ⟶ T` and a `T`-module `M` in a braided
Cartesian category, the forward composite-restriction component has carrier `𝟙 M.X`. -/
@[simp]
lemma restrictScalarsCompIso_hom_app_hom (f : R ⟶ S) (g : S ⟶ T)
    [IsRingHom f] [IsRingHom g] (M : ModuleObjCat T) :
    ((restrictScalarsCompIso f g).hom.app M).hom = 𝟙 M.X := rfl

/-- For internal ring maps `f : R ⟶ S`, `g : S ⟶ T` and a `T`-module `M` in a braided
Cartesian category, the inverse composite-restriction component has carrier `𝟙 M.X`. -/
@[simp]
lemma restrictScalarsCompIso_inv_app_hom (f : R ⟶ S) (g : S ⟶ T)
    [IsRingHom f] [IsRingHom g] (M : ModuleObjCat T) :
    ((restrictScalarsCompIso f g).inv.app M).hom = 𝟙 M.X := rfl

end ModuleObjCat

end CategoryTheory
