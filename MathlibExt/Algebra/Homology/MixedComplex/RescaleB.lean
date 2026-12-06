/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.MapFunctor
public import MathlibExt.Algebra.Homology.MixedComplex.ConnesConstruction

/-!
# Integer rescaling of a mixed operator

Multiplying the degree-one operator by an integer preserves the mixed-complex equations.
Maps into a rescaled target express the compatibility needed for operators which change
the weight of `B`. Additive functors preserve this compatibility, with unchanged underlying
chain maps. Rescaling also multiplies the actual cycle and homology operators by that integer.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Preadditive

universe u₁ u₂ v₁ v₂

namespace MixedComplex

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]

/-- Rescale only the degree-one mixed operator. -/
@[implicit_reducible]
def rescaleBFunctor (a : ℤ) : MixedComplex C ⥤ MixedComplex C where
  obj M :=
    { underlying := M.underlying
      B n := a • M.B n
      B_sq n := by
        rw [zsmul_comp, comp_zsmul, M.B_sq, smul_zero, smul_zero]
      B_b_zero := by
        rw [zsmul_comp, M.B_b_zero, smul_zero]
      anticomm n := by
        rw [zsmul_comp, comp_zsmul, ← smul_add, M.anticomm, smul_zero] }
  map f :=
    { underlying := f.underlying
      comm_B' n := by rw [comp_zsmul, zsmul_comp, f.comm_B] }
  map_id M := by
    apply hom_ext
    rfl
  map_comp f g := by
    apply hom_ext
    rfl

@[simp]
theorem rescaleBFunctor_obj_underlying (a : ℤ) (M : MixedComplex C) :
    ((rescaleBFunctor a).obj M).underlying = M.underlying :=
  rfl

@[simp]
theorem rescaleBFunctor_obj_B (a : ℤ) (M : MixedComplex C) (n : ℕ) :
    ((rescaleBFunctor a).obj M).B n = a • M.B n :=
  rfl

@[simp]
theorem rescaleBFunctor_map_underlying (a : ℤ) {M N : MixedComplex C} (f : M ⟶ N) :
    ((rescaleBFunctor a).map f).underlying = f.underlying :=
  rfl

instance (a : ℤ) : (rescaleBFunctor (C := C) a).Additive where
  map_add := by intros; apply hom_ext; rfl

instance (a : ℤ) : (rescaleBFunctor (C := C) a).Faithful where
  map_injective f g h := hom_ext f g (congrArg Hom.underlying h)

/-- Rescaling by one retains the mixed complex and its underlying maps. -/
@[implicit_reducible]
def rescaleBFunctorOneIso : rescaleBFunctor (C := C) 1 ≅ 𝟭 (MixedComplex C) :=
  NatIso.ofComponents (fun M =>
    { hom := { underlying := 𝟙 M.underlying, comm_B' := by intro n; simp }
      inv := { underlying := 𝟙 M.underlying, comm_B' := by intro n; simp }
      hom_inv_id := by apply hom_ext; simp
      inv_hom_id := by apply hom_ext; simp }) (by
    intro M N f
    apply hom_ext
    simp)

/-- Successive integer rescalings multiply their factors. -/
@[implicit_reducible]
def rescaleBFunctorCompIso (a b : ℤ) :
    rescaleBFunctor (C := C) a ⋙ rescaleBFunctor b ≅ rescaleBFunctor (b * a) :=
  NatIso.ofComponents (fun M =>
    { hom :=
        { underlying := 𝟙 M.underlying
          comm_B' := by intro n; simp [mul_smul] }
      inv :=
        { underlying := 𝟙 M.underlying
          comm_B' := by intro n; simp [mul_smul] }
      hom_inv_id := by apply hom_ext; simp
      inv_hom_id := by apply hom_ext; simp }) (by
    intro M N f
    apply hom_ext
    simp)

/-- Compose maps whose targets carry rescaled mixed operators. Their underlying chain
maps compose in the original complexes. -/
@[implicit_reducible]
def rescaledHomComp {M N P : MixedComplex C} {a b : ℤ}
    (f : M ⟶ (rescaleBFunctor a).obj N) (g : N ⟶ (rescaleBFunctor b).obj P) :
    M ⟶ (rescaleBFunctor (a * b)).obj P :=
  f ≫ (rescaleBFunctor a).map g ≫ (rescaleBFunctorCompIso b a).hom.app P

@[simp]
theorem rescaledHomComp_underlying {M N P : MixedComplex C} {a b : ℤ}
    (f : M ⟶ (rescaleBFunctor a).obj N) (g : N ⟶ (rescaleBFunctor b).obj P) :
    (rescaledHomComp f g).underlying = f.underlying ≫ g.underlying := by
  change (f.underlying ≫ g.underlying) ≫ 𝟙 P.underlying = _
  exact Category.comp_id _

section Abelian

variable [Abelian C]

/-- Rescaling the mixed operator rescales its induced cycle map, with unchanged cycle objects. -/
@[simp]
theorem cyclesB_rescaleBFunctor (a : ℤ) (M : MixedComplex C) (n : ℕ) :
    ((rescaleBFunctor a).obj M).cyclesB n = a • M.cyclesB n := by
  apply (cancel_mono (M.underlying.iCycles (n + 1))).1
  rw [((rescaleBFunctor a).obj M).cyclesB_iCycles, zsmul_comp, M.cyclesB_iCycles]
  exact comp_zsmul _ _ _

/-- Rescaling the mixed operator rescales the actual homology operator. -/
@[simp]
theorem homologyB_rescaleBFunctor (a : ℤ) (M : MixedComplex C) (n : ℕ) :
    ((rescaleBFunctor a).obj M).homologyB n = a • M.homologyB n := by
  apply (cancel_epi (M.underlying.homologyπ n)).1
  rw [((rescaleBFunctor a).obj M).homologyπ_homologyB, comp_zsmul,
    M.homologyπ_homologyB, cyclesB_rescaleBFunctor, zsmul_comp]

/-- A map into a rescaled target retains its integer weight on homology. -/
@[reassoc]
theorem rescaledHom_homologyB_naturality {M N : MixedComplex C} {a : ℤ}
    (f : M ⟶ (rescaleBFunctor a).obj N) (n : ℕ) :
    HomologicalComplex.homologyMap f.underlying n ≫ (a • N.homologyB n) =
      M.homologyB n ≫ HomologicalComplex.homologyMap f.underlying (n + 1) := by
  simpa only [homologyB_rescaleBFunctor] using M.homologyB_naturality n f

end Abelian

end MixedComplex

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D]

/-- Additive functors commute with integer rescaling of the mixed operator. Each component
of the comparison has the identity underlying chain map. -/
@[implicit_reducible]
def Functor.mapMixedComplexRescaleBIso (F : C ⥤ D) [F.Additive] (a : ℤ) :
    MixedComplex.rescaleBFunctor a ⋙ F.mapMixedComplex ≅
      F.mapMixedComplex ⋙ MixedComplex.rescaleBFunctor a :=
  NatIso.ofComponents (fun M =>
    { hom :=
        { underlying := 𝟙 ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj M.underlying)
          comm_B' := by
            intro n
            change 𝟙 _ ≫ (a • F.map (M.B n)) = F.map (a • M.B n) ≫ 𝟙 _
            rw [Category.id_comp, Category.comp_id, F.map_zsmul] }
      inv :=
        { underlying := 𝟙 ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj M.underlying)
          comm_B' := by
            intro n
            change 𝟙 _ ≫ F.map (a • M.B n) = (a • F.map (M.B n)) ≫ 𝟙 _
            rw [Category.id_comp, Category.comp_id, F.map_zsmul] }
      hom_inv_id := by apply MixedComplex.hom_ext; simp
      inv_hom_id := by apply MixedComplex.hom_ext; simp }) (by
    intro M N f
    apply MixedComplex.hom_ext
    change (F.mapHomologicalComplex (ComplexShape.down ℕ)).map f.underlying ≫ 𝟙 _ =
      𝟙 _ ≫ (F.mapHomologicalComplex (ComplexShape.down ℕ)).map f.underlying
    simp)

/-- Transport a map into an integer-rescaled target through an additive functor. The
rescaled operator remains in the target, and the chain map is the native mapped chain map. -/
@[implicit_reducible]
def Functor.mapRescaledMixedComplexHom (F : C ⥤ D) [F.Additive] (a : ℤ)
    {M N : MixedComplex C} (f : M ⟶ (MixedComplex.rescaleBFunctor a).obj N) :
    F.mapMixedComplex.obj M ⟶ (MixedComplex.rescaleBFunctor a).obj (F.mapMixedComplex.obj N) :=
  F.mapMixedComplex.map f ≫ (F.mapMixedComplexRescaleBIso a).hom.app N

@[simp]
theorem Functor.mapRescaledMixedComplexHom_underlying (F : C ⥤ D) [F.Additive] (a : ℤ)
    {M N : MixedComplex C} (f : M ⟶ (MixedComplex.rescaleBFunctor a).obj N) :
    (F.mapRescaledMixedComplexHom a f).underlying =
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).map f.underlying := by
  change (F.mapHomologicalComplex (ComplexShape.down ℕ)).map f.underlying ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- Natural transformations of additive functors retain the rescaled-target compatibility. -/
@[reassoc]
theorem NatTrans.mapRescaledMixedComplexHom_naturality {F G : C ⥤ D}
    [F.Additive] [G.Additive] (α : F ⟶ G) (a : ℤ) {M N : MixedComplex C}
    (f : M ⟶ (MixedComplex.rescaleBFunctor a).obj N) :
    α.mapMixedComplex.app M ≫ G.mapRescaledMixedComplexHom a f =
      F.mapRescaledMixedComplexHom a f ≫
        (MixedComplex.rescaleBFunctor a).map (α.mapMixedComplex.app N) := by
  apply MixedComplex.hom_ext
  simp only [MixedComplex.comp_underlying, Functor.mapRescaledMixedComplexHom_underlying,
    NatTrans.mapMixedComplex_app_underlying, MixedComplex.rescaleBFunctor_map_underlying]
  exact ((α.mapHomologicalComplex (ComplexShape.down ℕ)).naturality f.underlying).symm

/-- Mapping a composite of rescaled-target maps preserves the product weight and the
actual chain-map composition. -/
theorem Functor.mapRescaledMixedComplexHom_comp (F : C ⥤ D) [F.Additive]
    {M N P : MixedComplex C} {a b : ℤ}
    (f : M ⟶ (MixedComplex.rescaleBFunctor a).obj N)
    (g : N ⟶ (MixedComplex.rescaleBFunctor b).obj P) :
    F.mapRescaledMixedComplexHom (a * b) (MixedComplex.rescaledHomComp f g) =
      MixedComplex.rescaledHomComp (F.mapRescaledMixedComplexHom a f)
        (F.mapRescaledMixedComplexHom b g) := by
  apply MixedComplex.hom_ext
  rw [Functor.mapRescaledMixedComplexHom_underlying, MixedComplex.rescaledHomComp_underlying,
    MixedComplex.rescaledHomComp_underlying, Functor.mapRescaledMixedComplexHom_underlying,
    Functor.mapRescaledMixedComplexHom_underlying, Functor.map_comp]

end CategoryTheory
