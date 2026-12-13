/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.Preservation
public import MathlibExt.Algebra.Homology.MixedComplex.ConnesConstruction
public import MathlibExt.Algebra.Homology.TotalComplexExact

/-!
# Exact finite Connes totalization

The actual supporting cells of the Connes bicomplex are original mixed
degrees, and its other cells are zero. Their native coordinate isomorphisms
are natural. Pointwise mixed limits and colimits therefore pass through
the bicomplex construction. The finite diagonal totalization then preserves
finite limits and colimits under the original coefficient-category conditions.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open CategoryTheory.Preadditive HomologicalComplex HomologicalComplex₂

namespace MixedComplex

universe v vJ u uJ

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {J : Type uJ} [Category.{vJ} J]

private def connesCellFunctor (p q : ℕ) : MixedComplex C ⥤ C :=
  connesBicomplexFunctor ⋙ HomologicalComplex.eval _ (ComplexShape.down ℕ) p ⋙
    HomologicalComplex.eval C (ComplexShape.down ℕ) q

private def connesSupportedCellNatIso (p q : ℕ) (h : p ≤ q) :
    connesCellFunctor (C := C) p q ≅ evaluation C (q - p) :=
  NatIso.ofComponents (fun M => M.connesBicomplexCellIso p q h) (fun {M N} f => by
    change (ChainComplex.mixedColumnMap f.underlying p).f q ≫
        (ChainComplex.mixedColumnIso N.underlying p (q - p) q (Nat.sub_add_cancel h)).hom =
      (ChainComplex.mixedColumnIso M.underlying p (q - p) q (Nat.sub_add_cancel h)).hom ≫
        f.underlying.f (q - p)
    rw [ChainComplex.mixedColumnMap_f_eq f.underlying p (q - p) q (Nat.sub_add_cancel h)]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

private theorem connesUnsupportedCellFunctor_isZero (p q : ℕ) (h : q < p) :
    IsZero (connesCellFunctor (C := C) p q) := by
  rw [IsZero.iff_id_eq_zero]
  apply NatTrans.ext
  funext M
  exact (M.connesBicomplex_isZero_cell p q h).eq_of_src _ _

/-- The original mapped-column functor is additive on all mixed maps. -/
instance instConnesBicomplexFunctorAdditive : (connesBicomplexFunctor (C := C)).Additive where
  map_add {M N} f g := by
    apply HomologicalComplex.hom_ext
    intro p
    apply HomologicalComplex.hom_ext
    intro q
    by_cases h : p ≤ q
    · change (ChainComplex.mixedColumnMap (f.underlying + g.underlying) p).f q =
        (ChainComplex.mixedColumnMap f.underlying p).f q +
          (ChainComplex.mixedColumnMap g.underlying p).f q
      rw [ChainComplex.mixedColumnMap_f_eq _ p (q - p) q (Nat.sub_add_cancel h),
        ChainComplex.mixedColumnMap_f_eq _ p (q - p) q (Nat.sub_add_cancel h),
        ChainComplex.mixedColumnMap_f_eq _ p (q - p) q (Nat.sub_add_cancel h)]
      simp only [HomologicalComplex.add_f_apply, comp_add, add_comp]
    · exact (M.connesBicomplex_isZero_cell p q (by omega)).eq_of_src _ _

/-- Every available coefficient limit passes through the actual Connes cells. -/
noncomputable instance instConnesBicomplexFunctorPreservesLimitsOfShape [HasLimitsOfShape J C] :
    PreservesLimitsOfShape J (connesBicomplexFunctor (C := C)) := by
  apply HomologicalComplex.preservesLimitsOfShape_of_eval
  intro p
  apply HomologicalComplex.preservesLimitsOfShape_of_eval
  intro q
  change PreservesLimitsOfShape J (connesCellFunctor (C := C) p q)
  by_cases h : p ≤ q
  · exact preservesLimitsOfShape_of_natIso (connesSupportedCellNatIso p q h).symm
  · exact Functor.preservesLimitsOfShape_of_isZero _
      (connesUnsupportedCellFunctor_isZero p q (by omega)) J

/-- Every available coefficient colimit passes through the actual Connes cells. -/
noncomputable instance instConnesBicomplexFunctorPreservesColimitsOfShape [HasColimitsOfShape J C] :
    PreservesColimitsOfShape J (connesBicomplexFunctor (C := C)) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro p
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro q
  change PreservesColimitsOfShape J (connesCellFunctor (C := C) p q)
  by_cases h : p ≤ q
  · exact preservesColimitsOfShape_of_natIso (connesSupportedCellNatIso p q h).symm
  · exact Functor.preservesColimitsOfShape_of_isZero _
      (connesUnsupportedCellFunctor_isZero p q (by omega)) J

variable [HasFiniteCoproducts C]

/-- The original finite-diagonal Connes total is functorial in any preadditive
coefficient category with zero object and finite coproducts. -/
def connesFiniteTotalFunctor : MixedComplex C ⥤ ChainComplex C ℕ :=
  connesBicomplexFunctor ⋙ HomologicalComplex₂.totalFunctor C
    (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)

@[simp] theorem connesFiniteTotalFunctor_obj (M : MixedComplex C) :
    connesFiniteTotalFunctor.obj M = M.connesTotal := rfl

@[simp] theorem connesFiniteTotalFunctor_map {M N : MixedComplex C} (f : M ⟶ N) :
    connesFiniteTotalFunctor.map f =
      HomologicalComplex₂.total.map (M.connesBicomplexMap f) (ComplexShape.down ℕ) := rfl

instance instConnesFiniteTotalFunctorAdditive : (connesFiniteTotalFunctor (C := C)).Additive where
  map_add {M N} f g := by
    apply HomologicalComplex.hom_ext
    intro n
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    simp only [connesFiniteTotalFunctor_map, HomologicalComplex.add_f_apply, comp_add,
      HomologicalComplex₂.ιTotal_map]
    have hb := congrArg (fun f => (f.f p).f q)
      ((connesBicomplexFunctor (C := C)).map_add f g)
    simpa only [HomologicalComplex.add_f_apply, add_comp] using
      congrArg (fun a => a ≫ N.connesBicomplex.ιTotal (ComplexShape.down ℕ) p q n h) hb

/-- The finite Connes total preserves finite limits when the coefficient
category has finite limits. Its diagonal sums are finite biproducts. -/
noncomputable instance instConnesFiniteTotalFunctorPreservesFiniteLimits [HasFiniteLimits C] :
    PreservesFiniteLimits (connesFiniteTotalFunctor (C := C)) := by
  letI : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteCoproducts
  letI : PreservesFiniteLimits (connesBicomplexFunctor (C := C)) :=
    ⟨fun _ _ _ => inferInstance⟩
  change PreservesFiniteLimits (connesBicomplexFunctor ⋙
    HomologicalComplex₂.totalFunctor C (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ))
  infer_instance

/-- Finite coefficient colimits pass through the same original Connes total. -/
noncomputable instance instConnesFiniteTotalFunctorPreservesFiniteColimits [HasFiniteColimits C] :
    PreservesFiniteColimits (connesFiniteTotalFunctor (C := C)) := by
  letI : PreservesFiniteColimits (connesBicomplexFunctor (C := C)) :=
    ⟨fun _ _ _ => inferInstance⟩
  change PreservesFiniteColimits (connesBicomplexFunctor ⋙
    HomologicalComplex₂.totalFunctor C (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ))
  infer_instance

/-- The original finite Connes total sends actual short exact mixed sequences
to native short exact sequences of chain complexes. -/
theorem connesFiniteTotalFunctor_map_shortExact [HasFiniteLimits C] [HasFiniteColimits C]
    (S : ShortComplex (MixedComplex C)) (hS : S.ShortExact) :
    (S.map (connesFiniteTotalFunctor (C := C))).ShortExact :=
  hS.map_of_exact _

end MixedComplex
