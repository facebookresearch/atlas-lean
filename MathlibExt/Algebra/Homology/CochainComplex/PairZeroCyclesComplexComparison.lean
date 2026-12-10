/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CochainComplex.PairInjectiveResolution
public import Mathlib.Algebra.Homology.ComplexShapeSigns

/-!
# The actual signed cycles image of the pair resolution

Finite successor iterations identify their degree-n modules with Vᵖ⁺ⁿ.
The original differential acquires the constant sign (−1)ᵖ in that
iterate. Applying native zeroth cycles to I(SᵖV) therefore gives Vᵖ,
and the actual next resolution differential is (−1)ᵖ⁺¹d_V. All index
transports are the native equal-index isomorphisms of the original V.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uR uM

namespace CochainComplex

variable {R : Type uR} [Ring R]

private theorem nat_negOnePow_succ (p : ℕ) :
    ((p + 1 : ℕ) : ℤ).negOnePow = -(p : ℤ).negOnePow := by
  rw [Nat.cast_add, Nat.cast_one, Int.negOnePow_succ]

/-- The actual equal-index chart of a finite successor iterate. -/
def successorIterateTermIso (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    ∀ p n : ℕ, (successorIterate V p).X n ≅ V.X (p + n)
  | 0, n => V.XIsoOfEq (show n = 0 + n by omega)
  | p + 1, n => successorIterateTermIso V p (n + 1) ≪≫
      V.XIsoOfEq (show p + (n + 1) = (p + 1) + n by omega)

/-- The actual equal-index charts preserve every original cochain map. -/
@[reassoc]
theorem successorIterateTermIso_naturality
    {V W : CochainComplex (ModuleCat.{uM} R) ℕ} (f : V ⟶ W) (p n : ℕ) :
    ((successorIterateFunctor p).map f).f n ≫ (successorIterateTermIso W p n).hom =
      (successorIterateTermIso V p n).hom ≫ f.f (p + n) := by
  induction p generalizing n with
  | zero =>
    simpa only [successorIterateFunctor, successorIterateTermIso,
      CategoryTheory.Functor.id_map] using
      HomologicalComplex.XIsoOfEq_hom_naturality f (show n = 0 + n by omega)
  | succ p ih =>
    change ((successorIterateFunctor p).map f).f (n + 1) ≫
        ((successorIterateTermIso W p (n + 1)).hom ≫
          (W.XIsoOfEq (show p + (n + 1) = (p + 1) + n by omega)).hom) =
      ((successorIterateTermIso V p (n + 1)).hom ≫
          (V.XIsoOfEq (show p + (n + 1) = (p + 1) + n by omega)).hom) ≫
        f.f ((p + 1) + n)
    rw [← Category.assoc, ih (n + 1), Category.assoc,
      HomologicalComplex.XIsoOfEq_hom_naturality, ← Category.assoc]

/-- The iterate's actual differential retains the original differential
and exactly the earned constant integer phase. -/
@[reassoc]
theorem successorIterateTermIso_d (V : CochainComplex (ModuleCat.{uM} R) ℕ) (p n : ℕ) :
    (successorIterate V p).d n (n + 1) ≫ (successorIterateTermIso V p (n + 1)).hom =
      (successorIterateTermIso V p n).hom ≫
        ((p : ℤ).negOnePow • V.d (p + n) (p + (n + 1))) := by
  induction p generalizing n with
  | zero =>
    simp only [successorIterate, successorIterateFunctor, CategoryTheory.Functor.id_obj,
      successorIterateTermIso, Nat.zero_add, HomologicalComplex.XIsoOfEq_rfl,
      Iso.refl_hom, Int.negOnePow_zero, one_smul, Category.id_comp, Category.comp_id]
  | succ p ih =>
    simp only [successorIterate, successorIterateFunctor, CategoryTheory.Functor.comp_obj,
      successorComplex, CochainComplex.of_d, successorIterateTermIso, Iso.trans_hom]
    change -(successorIterate V p).d (n + 1) ((n + 1) + 1) ≫
        ((successorIterateTermIso V p ((n + 1) + 1)).hom ≫
          (V.XIsoOfEq (show p + ((n + 1) + 1) = (p + 1) + (n + 1) by omega)).hom) =
      ((successorIterateTermIso V p (n + 1)).hom ≫
          (V.XIsoOfEq (show p + (n + 1) = (p + 1) + n by omega)).hom) ≫
        (((p + 1 : ℕ) : ℤ).negOnePow • V.d ((p + 1) + n) ((p + 1) + (n + 1)))
    calc
      _ = -((successorIterate V p).d (n + 1) ((n + 1) + 1) ≫
            (successorIterateTermIso V p ((n + 1) + 1)).hom) ≫
          (V.XIsoOfEq (show p + ((n + 1) + 1) = (p + 1) + (n + 1) by omega)).hom := by
        rw [← Category.assoc, Preadditive.neg_comp]
      _ = -((successorIterateTermIso V p (n + 1)).hom ≫
            ((p : ℤ).negOnePow • V.d (p + (n + 1)) (p + ((n + 1) + 1)))) ≫
          (V.XIsoOfEq (show p + ((n + 1) + 1) = (p + 1) + (n + 1) by omega)).hom := by
        rw [ih (n + 1)]
      _ = (successorIterateTermIso V p (n + 1)).hom ≫
          ((-(p : ℤ).negOnePow) •
            (V.d (p + (n + 1)) (p + ((n + 1) + 1)) ≫
              (V.XIsoOfEq (show p + ((n + 1) + 1) = (p + 1) + (n + 1) by omega)).hom)) := by
        rw [Preadditive.neg_comp, Category.assoc, Linear.units_smul_comp,
          ← Preadditive.comp_neg, ← Units.neg_smul]
      _ = (successorIterateTermIso V p (n + 1)).hom ≫
          (((p + 1 : ℕ) : ℤ).negOnePow •
            V.d (p + (n + 1)) ((p + 1) + (n + 1))) := by
        rw [HomologicalComplex.d_comp_XIsoOfEq_hom, nat_negOnePow_succ]
      _ = _ := by
        symm
        rw [Category.assoc, Linear.comp_units_smul,
          HomologicalComplex.XIsoOfEq_hom_comp_d]

/-- Native zeroth cycles of the actual p-th pair-resolution object
are the original module Vᵖ, through the constructed index chart. -/
def zeroCyclesResolutionTermIso (V : CochainComplex (ModuleCat.{uM} R) ℕ) (p : ℕ) :
    (zeroCyclesFunctor (R := R)).obj ((pairResolutionComplex V).X p) ≅ V.X p :=
  zeroCyclesPairIso (successorIterate V p) ≪≫ successorIterateTermIso V p 0

/-- The actual resolution-term chart preserves the original coefficient
map in every resolution degree. -/
@[reassoc]
theorem zeroCyclesResolutionTermIso_naturality
    {V W : CochainComplex (ModuleCat.{uM} R) ℕ} (f : V ⟶ W) (p : ℕ) :
    (zeroCyclesFunctor (R := R)).map (((pairResolutionFunctor (R := R)).map f).f p) ≫
        (zeroCyclesResolutionTermIso W p).hom =
      (zeroCyclesResolutionTermIso V p).hom ≫ f.f p := by
  change (zeroCyclesFunctor (R := R)).map
      ((injectivePairFunctor (R := R)).map ((successorIterateFunctor p).map f)) ≫
        ((zeroCyclesPairIso (successorIterate W p)).hom ≫
          (successorIterateTermIso W p 0).hom) =
      ((zeroCyclesPairIso (successorIterate V p)).hom ≫
          (successorIterateTermIso V p 0).hom) ≫ f.f p
  rw [← Category.assoc, zeroCyclesPairIso_naturality, Category.assoc,
    successorIterateTermIso_naturality, Nat.add_zero, ← Category.assoc]

private theorem successorIterateTermIso_succ_zero_hom
    (V : CochainComplex (ModuleCat.{uM} R) ℕ) (p : ℕ) :
    (successorIterateTermIso V (p + 1) 0).hom = (successorIterateTermIso V p 1).hom := by
  change (successorIterateTermIso V p 1).hom ≫
    (V.XIsoOfEq (show p + 1 = (p + 1) + 0 by omega)).hom = _
  rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]

/-- Applying the actual native cycles functor to every actual resolution
differential gives the original V differential with sign (−1)ᵖ⁺¹. -/
@[reassoc]
theorem zeroCyclesResolutionTermIso_d
    (V : CochainComplex (ModuleCat.{uM} R) ℕ) (p : ℕ) :
    (zeroCyclesFunctor (R := R)).map ((pairResolutionComplex V).d p (p + 1)) ≫
        (zeroCyclesResolutionTermIso V (p + 1)).hom =
      (zeroCyclesResolutionTermIso V p).hom ≫
        (((p + 1 : ℕ) : ℤ).negOnePow • V.d p (p + 1)) := by
  rw [pairResolutionComplex_d]
  simp only [zeroCyclesResolutionTermIso, Iso.trans_hom,
    successorIterateTermIso_succ_zero_hom]
  rw [← Category.assoc, zeroCyclesPairIso_successor_differential, Category.assoc,
    Preadditive.neg_comp, successorIterateTermIso_d]
  rw [Nat.add_zero, Nat.zero_add, ← Preadditive.comp_neg, ← Units.neg_smul,
    ← nat_negOnePow_succ, ← Category.assoc]

/-- The actual signed target complex of the cycles image of this
resolution, with all original modules and differentials retained. -/
def alternatingDifferentialComplex (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    CochainComplex (ModuleCat.{uM} R) ℕ :=
  CochainComplex.of V.X (fun p => ((p + 1 : ℕ) : ℤ).negOnePow • V.d p (p + 1)) (fun p => by
    rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
      V.d_comp_d, smul_zero])

/-- The actual alternating-differential construction retains every
original component of a coefficient map. -/
def alternatingDifferentialFunctor : CochainComplex (ModuleCat.{uM} R) ℕ ⥤
    CochainComplex (ModuleCat.{uM} R) ℕ where
  obj := alternatingDifferentialComplex
  map f := CochainComplex.ofHom f.f (fun p => by
    simp only [alternatingDifferentialComplex, CochainComplex.of_d]
    rw [Linear.comp_units_smul, Linear.units_smul_comp, f.comm])
  map_id V := by ext p; rfl
  map_comp f g := by ext p; rfl

/-- The native cycles image of the actual resolution is the original
complex with its earned alternating differential, by the actual term maps. -/
def zeroCyclesPairResolutionComplexIso (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    letI := zeroCyclesFunctor_additive (R := R)
    ((zeroCyclesFunctor (R := R)).mapHomologicalComplex (.up ℕ)).obj
        (pairResolutionComplex V) ≅ alternatingDifferentialComplex V := by
  letI := zeroCyclesFunctor_additive (R := R)
  exact HomologicalComplex.isoOfComponents (zeroCyclesResolutionTermIso V) (by
    intro p p' hp
    change p + 1 = p' at hp
    subst p'
    simpa only [alternatingDifferentialComplex, CochainComplex.of_d] using
      (zeroCyclesResolutionTermIso_d V p).symm)

/-- The complete signed cycles/resolution comparison is natural for
the actual coefficient maps. It is built from the native term charts
and their original differential equations. -/
def zeroCyclesPairResolutionNatIso :
    letI := zeroCyclesFunctor_additive (R := R)
    pairResolutionFunctor (R := R) ⋙
        (zeroCyclesFunctor (R := R)).mapHomologicalComplex (.up ℕ) ≅
      alternatingDifferentialFunctor := by
  letI := zeroCyclesFunctor_additive (R := R)
  exact NatIso.ofComponents zeroCyclesPairResolutionComplexIso (by
    intro V W f
    ext p
    change (zeroCyclesFunctor (R := R)).map (((pairResolutionFunctor (R := R)).map f).f p) ≫
        (zeroCyclesResolutionTermIso W p).hom =
      (zeroCyclesResolutionTermIso V p).hom ≫ f.f p
    exact zeroCyclesResolutionTermIso_naturality f p)

end CochainComplex
