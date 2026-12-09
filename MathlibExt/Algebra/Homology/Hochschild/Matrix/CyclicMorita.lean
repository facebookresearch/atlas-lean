/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.Matrix.CyclicBicomplexTrace
public import MathlibExt.Algebra.Homology.Hochschild.Matrix.Morita
public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.ConnesBoundary
public import MathlibExt.Algebra.Homology.FirstQuadrantTotalQuasiIso
public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.UnitalComparison
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Finite matrix trace and cyclic Morita invariance

Let k be a commutative ring and A a possibly noncommutative unital k-algebra.
Choose b in Fin r, so the finite matrix stage is nonempty. Generalized trace is a
quasi-isomorphism on every column of the full cyclic bicomplex: finite Hochschild
Morita invariance handles the even columns, and unit insertion contracts the odd
columns. The native first-quadrant total criterion gives cyclic Morita invariance
in every degree.

Top-left zero extension between positive matrix stages induces the compatible
homology isomorphism. Exact carrier lifting retains an independent extra universe.
The imported trace remains defined at the empty matrix stage. The ground ring and
algebra carrier universes are independent, and A has arbitrary unital multiplication.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v t

namespace ModuleCat.Algebra.Hochschild.Matrix

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]

private theorem truncatedHomology_isZero (n : ℕ) :
    IsZero ((NonUnital.bPrimeComplex k A).homology n) := by
  apply (IsZero.iff_id_eq_zero _).2
  simpa only [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero]
    using (NonUnital.bPrimeContraction k A).homologyMap_eq n

private theorem oddColumnHomology_isZero (p : ℕ) (hp : ¬ Even p) (n : ℕ) :
    IsZero (((NonUnital.cyclicBicomplex k A).X p).homology n) := by
  change IsZero ((NonUnital.cyclicColumn k A p).homology n)
  rw [NonUnital.cyclicColumn_odd k A p hp]
  exact truncatedHomology_isZero k A n

private theorem oddColumnTrace_quasiIso (r p : ℕ) (hp : ¬ Even p) :
    QuasiIso ((cyclicBicomplexTrace k A r).f p) := by
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (oddColumnHomology_isZero k (Matrix (Fin r) (Fin r) A) p hp n).isIso
    (oddColumnHomology_isZero k A p hp n)
    (HomologicalComplex.homologyMap ((cyclicBicomplexTrace k A r).f p) n)

private def evenColumnIso (p : ℕ) (hp : Even p) :
    (NonUnital.cyclicBicomplex k A).X p ≅ (NonUnital.cyclicBicomplex k A).X 0 := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n => Iso.refl _) ?_
  intro i j hij
  change j + 1 = i at hij
  subst i
  change 𝟙 _ ≫ ((NonUnital.cyclicBicomplex k A).X 0).d (j + 1) j =
    ((NonUnital.cyclicBicomplex k A).X p).d (j + 1) j ≫ 𝟙 _
  simp only [NonUnital.cyclicBicomplex_vertical, ite_eq_left hp,
    ite_eq_left (show Even (0 : ℕ) from ⟨0, rfl⟩), Category.id_comp, Category.comp_id]

private theorem evenColumnIso_hom_f (p : ℕ) (hp : Even p) (n : ℕ) :
    (evenColumnIso k A p hp).hom.f n = 𝟙 (chainLevel k A A n) := rfl

private theorem evenColumnTrace_square (r p : ℕ) (hp : Even p) :
    (cyclicBicomplexTrace k A r).f p ≫ (evenColumnIso k A p hp).hom =
      (evenColumnIso k (Matrix (Fin r) (Fin r) A) p hp).hom ≫
        (cyclicBicomplexTrace k A r).f 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, evenColumnIso_hom_f,
    Category.id_comp, Category.comp_id, cyclicBicomplexTrace_f_f]

section EvenTrace

-- Fix the canonical self actions before entering the matrix-coefficient instance scope.
private abbrev regularComplex (B : Type v) [Ring B] [Algebra k B] := chainComplex k B B
private def sameComplexIsoUnital (B : Type v) [Ring B] [Algebra k B] :
    (NonUnital.cyclicBicomplex k B).X 0 ≅ regularComplex k B :=
  (eqToIso (NonUnital.cyclicColumn_even k B 0 ⟨0, rfl⟩)) ≪≫
    (show NonUnital.bComplex k B ≅ regularComplex k B from
      NonUnital.complexIsoUnital (k := k) (A := B) (M := B))

private theorem sameComplexIsoUnital_hom_f (B : Type v) [Ring B] [Algebra k B] (n : ℕ) :
    (sameComplexIsoUnital k B).hom.f n = 𝟙 (chainLevel k B B n) := by
  change (eqToHom (NonUnital.cyclicColumn_even k B 0 ⟨0, rfl⟩)).f n ≫
    (NonUnital.complexIsoUnital (k := k) (A := B) (M := B)).hom.f n = _
  rw [HomologicalComplex.eqToHom_f, NonUnital.complexIsoUnital_hom_f]
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  exact Category.id_comp _

private theorem sameComplexIsoUnital_inv_f (B : Type v) [Ring B] [Algebra k B] (n : ℕ) :
    (sameComplexIsoUnital k B).inv.f n = 𝟙 (chainLevel k B B n) := by
  change (NonUnital.complexIsoUnital (k := k) (A := B) (M := B)).inv.f n ≫
    (eqToHom (NonUnital.cyclicColumn_even k B 0 ⟨0, rfl⟩).symm).f n = _
  rw [NonUnital.complexIsoUnital_inv_f, HomologicalComplex.eqToHom_f]
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  exact Category.id_comp _

attribute [local instance] Coefficients.leftModule Coefficients.rightModule
  Coefficients.commute Coefficients.leftTower Coefficients.rightTower
  ModuleCat.Algebra.Hochschild.uliftSMulCommClass

private theorem matrixSelfComplex_eq (r : ℕ) :
    chainComplex k (Matrix (Fin r) (Fin r) A) (Matrix (Fin r) (Fin r) A) =
      regularComplex k (Matrix (Fin r) (Fin r) A) := by
  simp only [regularComplex, Coefficients.leftModule_self_eq A (Fin r),
    Coefficients.rightModule_self_eq A (Fin r)]

private def matrixSelfComplexIso (r : ℕ) :
    chainComplex k (Matrix (Fin r) (Fin r) A) (Matrix (Fin r) (Fin r) A) ≅
      regularComplex k (Matrix (Fin r) (Fin r) A) :=
  eqToIso (matrixSelfComplex_eq k A r)

private theorem matrixSelfComplexIso_hom_f (r n : ℕ) :
    (matrixSelfComplexIso k A r).hom.f n =
      𝟙 (chainLevel k (Matrix (Fin r) (Fin r) A) (Matrix (Fin r) (Fin r) A) n) := by
  change (eqToHom (matrixSelfComplex_eq k A r)).f n = _
  rw [HomologicalComplex.eqToHom_f]
  rfl

private abbrev wholeLift : ModuleCat.{max u v} k ⥤ ModuleCat.{max u v} k :=
  ModuleCat.uliftFunctor.{max u v, max u v} k
private abbrev liftComplex := (wholeLift.{u, v} k).mapHomologicalComplex (ComplexShape.down ℕ)

private def sourceLiftIso (r : ℕ) :
    chainComplex k (Matrix (Fin r) (Fin r) A)
      (ULift.{max u v} (Matrix (Fin r) (Fin r) A)) ≅
        (liftComplex.{u, v} k).obj ((NonUnital.cyclicBicomplex k
          (Matrix (Fin r) (Fin r) A)).X 0) :=
  coefficientLiftComplexIso k (Matrix (Fin r) (Fin r) A) (Matrix (Fin r) (Fin r) A) ≪≫
    (liftComplex.{u, v} k).mapIso (matrixSelfComplexIso k A r) ≪≫
    (liftComplex.{u, v} k).mapIso (sameComplexIsoUnital k (Matrix (Fin r) (Fin r) A)).symm

private def targetLiftIso :
    chainComplex k A (ULift.{max u v} A) ≅
      (liftComplex.{u, v} k).obj ((NonUnital.cyclicBicomplex k A).X 0) :=
  coefficientLiftComplexIso k A A ≪≫
    (liftComplex.{u, v} k).mapIso (sameComplexIsoUnital k A).symm

private theorem sourceLiftIso_hom_f (r n : ℕ) :
    ((sourceLiftIso k A r).hom.f n).hom =
      (coefficientLiftEquiv k (Matrix (Fin r) (Fin r) A)
        (Matrix (Fin r) (Fin r) A) n).toLinearMap := by
  simpa only [sourceLiftIso, Iso.trans_hom, HomologicalComplex.comp_f,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapHomologicalComplex_map_f,
    Iso.symm_hom, matrixSelfComplexIso_hom_f, sameComplexIsoUnital_inv_f,
    CategoryTheory.Functor.map_id, Category.comp_id] using
    (coefficientLiftComplexIso_hom_f k (Matrix (Fin r) (Fin r) A)
      (Matrix (Fin r) (Fin r) A) n)

private theorem targetLiftIso_hom_f (n : ℕ) :
    ((targetLiftIso k A).hom.f n).hom = (coefficientLiftEquiv k A A n).toLinearMap := by
  simpa only [targetLiftIso, Iso.trans_hom, HomologicalComplex.comp_f,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapHomologicalComplex_map_f,
    Iso.symm_hom, sameComplexIsoUnital_inv_f, CategoryTheory.Functor.map_id,
    Category.comp_id] using (coefficientLiftComplexIso_hom_f k A A n)

private theorem liftedTrace_square (r : ℕ) :
    (sourceLiftIso k A r).hom ≫
        (liftComplex.{u, v} k).map ((cyclicBicomplexTrace k A r).f 0) =
      traceChainMapAt.{0} k A A (Fin r) ≫ (targetLiftIso k A).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change ((wholeLift.{u, v} k).map (((cyclicBicomplexTrace k A r).f 0).f n)).hom
      (((sourceLiftIso k A r).hom.f n).hom z) =
    ((targetLiftIso k A).hom.f n).hom (((traceChainMapAt.{0} k A A (Fin r)).f n).hom z)
  rw [sourceLiftIso_hom_f, targetLiftIso_hom_f, cyclicBicomplexTrace_f_f]
  change ULift.up (generalizedTrace k (Fin r) n
      ((coefficientLiftEquiv k (Matrix (Fin r) (Fin r) A)
        (Matrix (Fin r) (Fin r) A) n) z).down) =
    (coefficientLiftEquiv k A A n) (traceLinearLiftAt.{0} k A A (Fin r) n z)
  apply ULift.ext
  change generalizedTrace k (Fin r) n
      ((coefficientUnliftEquiv k (Matrix (Fin r) (Fin r) A)
        (Matrix (Fin r) (Fin r) A) n) z) =
    coefficientUnliftEquiv k A A n (traceLinearLiftAt.{0} k A A (Fin r) n z)
  exact (traceLinearLiftAt_down.{0} k A A (Fin r) n z).symm

/-- Finite matrix trace on column zero is a quasi-isomorphism; the selected corner exists. -/
theorem evenColumnTrace_quasiIso (r : ℕ) (b : Fin r) :
    QuasiIso ((cyclicBicomplexTrace k A r).f 0) := by
  have hMorita : QuasiIso (traceChainMapAt.{0} k A A (Fin r)) :=
    (Morita.finiteEquivalenceAt.{0} k A A (Fin r) b).quasiIso_hom
  let e := Arrow.isoMk' (traceChainMapAt.{0} k A A (Fin r))
    ((liftComplex.{u, v} k).map ((cyclicBicomplexTrace k A r).f 0))
    (sourceLiftIso k A r) (targetLiftIso k A) (liftedTrace_square k A r)
  have hLift : QuasiIso ((liftComplex.{u, v} k).map ((cyclicBicomplexTrace k A r).f 0)) :=
    (quasiIso_iff_of_arrow_mk_iso _ _ e).mp hMorita
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology
    ((cyclicBicomplexTrace k A r).f 0) (wholeLift.{u, v} k)).mp hLift


end EvenTrace

/-- For a nonempty finite matrix index, generalized trace is a quasi-isomorphism on
 every column of the full cyclic bicomplex. Even columns use finite Hochschild
 Morita invariance; odd columns are contracted by unit insertion. -/
theorem cyclicBicomplexTrace_objwise_quasiIso (r : ℕ) (b : Fin r) (p : ℕ) :
    QuasiIso ((cyclicBicomplexTrace k A r).f p) := by
  by_cases hp : Even p
  · let e : Arrow.mk ((cyclicBicomplexTrace k A r).f p) ≅
        Arrow.mk ((cyclicBicomplexTrace k A r).f 0) :=
      Arrow.isoMk' ((cyclicBicomplexTrace k A r).f p)
        ((cyclicBicomplexTrace k A r).f 0)
        (evenColumnIso k (Matrix (Fin r) (Fin r) A) p hp)
        (evenColumnIso k A p hp) (evenColumnTrace_square k A r p hp).symm
    exact (quasiIso_iff_of_arrow_mk_iso _ _ e).2 (evenColumnTrace_quasiIso k A r b)
  · exact oddColumnTrace_quasiIso k A r p hp

/-- For r>0, closed-cycle generalized trace induces a quasi-isomorphism of the full
 cyclic totals. The native first-quadrant criterion applies to the actual column
 maps, with their signed total differentials. -/
theorem cyclicTotalTrace_quasiIso (r : ℕ) (b : Fin r) :
    QuasiIso (cyclicTotalTrace k A r) := by
  exact HomologicalComplex₂.quasiIso_totalMap_of_objwise_firstQuadrant
    (cyclicBicomplexTrace k A r) (cyclicBicomplexTrace_objwise_quasiIso k A r b)

/-- For a commutative ground ring k, a possibly noncommutative unital k-algebra A,
 r>0 and n≥0, generalized matrix trace gives HC_n(Mat_r(A)/k) ≅ HC_n(A/k).
 The isomorphism is obtained from the proved total quasi-isomorphism. -/
def cyclicMoritaIso (r : ℕ) (b : Fin r) (n : ℕ) :
    NonUnital.cyclicHomology k (Matrix (Fin r) (Fin r) A) n ≅
      NonUnital.cyclicHomology k A n := by
  letI : QuasiIso (cyclicTotalTrace k A r) := cyclicTotalTrace_quasiIso k A r b
  exact isoOfQuasiIsoAt (cyclicTotalTrace k A r) n

/-- The forward cyclic Morita isomorphism is the homology map of the actual
 generalized-trace total map. -/
@[simp]
theorem cyclicMoritaIso_hom (r : ℕ) (b : Fin r) (n : ℕ) :
    (cyclicMoritaIso k A r b n).hom = cyclicHomologyTrace k A r n := rfl

/-- The cyclic Morita isomorphism is independent of the corner chosen to prove
 the finite Hochschild comparison: its forward map is always generalized trace. -/
theorem cyclicMoritaIso_choice (r : ℕ) (b c : Fin r) (n : ℕ) :
    cyclicMoritaIso k A r b n = cyclicMoritaIso k A r c n := by
  apply Iso.ext
  rfl

/-- Top-left zero extension between positive matrix stages is a quasi-isomorphism
 on cyclic totals. Positivity of the target follows from r≤s and the source corner;
 no extra hypothesis on the ground ring or algebra is used. -/
theorem cyclicZeroExtend_quasiIso {r s : ℕ} (h : r ≤ s) (b : Fin r) :
    QuasiIso (NonUnital.cyclicTotalHom (Matrix.zeroExtendAlgHom (k := k) (A := A) h)) := by
  let c : Fin s := ⟨b.val, lt_of_lt_of_le b.isLt h⟩
  letI : QuasiIso (cyclicTotalTrace k A s) := cyclicTotalTrace_quasiIso k A s c
  letI : QuasiIso
      (NonUnital.cyclicTotalHom (Matrix.zeroExtendAlgHom (k := k) (A := A) h) ≫
        cyclicTotalTrace k A s) := by
    rw [cyclicTotal_zeroExtend_trace k A h]
    exact cyclicTotalTrace_quasiIso k A r b
  exact quasiIso_of_comp_right
    (NonUnital.cyclicTotalHom (Matrix.zeroExtendAlgHom (k := k) (A := A) h))
    (cyclicTotalTrace k A s)

/-- Top-left zero extension between positive matrix stages induces an isomorphism
 HC_n(Mat_r(A)/k) ≅ HC_n(Mat_s(A)/k) in every degree. -/
def cyclicZeroExtendHomologyIso {r s : ℕ} (h : r ≤ s) (b : Fin r) (n : ℕ) :
    NonUnital.cyclicHomology k (Matrix (Fin r) (Fin r) A) n ≅
      NonUnital.cyclicHomology k (Matrix (Fin s) (Fin s) A) n := by
  letI : QuasiIso (NonUnital.cyclicTotalHom
      (Matrix.zeroExtendAlgHom (k := k) (A := A) h)) := cyclicZeroExtend_quasiIso k A h b
  exact isoOfQuasiIsoAt
    (NonUnital.cyclicTotalHom (Matrix.zeroExtendAlgHom (k := k) (A := A) h)) n

/-- The stage-extension homology isomorphism is induced by the actual zero-padding map. -/
@[simp]
theorem cyclicZeroExtendHomologyIso_hom {r s : ℕ} (h : r ≤ s) (b : Fin r) (n : ℕ) :
    (cyclicZeroExtendHomologyIso k A h b n).hom =
      NonUnital.cyclicHomologyMap (Matrix.zeroExtendAlgHom (k := k) (A := A) h) n := rfl

/-- Generalized-trace Morita isomorphisms identify the stage-extension isomorphism
 with the identity on HC_n(A/k), for every positive pair of matrix stages. -/
@[reassoc]
theorem cyclicZeroExtendHomologyIso_trace {r s : ℕ} (h : r ≤ s)
    (b : Fin r) (c : Fin s) (n : ℕ) :
    (cyclicZeroExtendHomologyIso k A h b n).hom ≫ (cyclicMoritaIso k A s c n).hom =
      (cyclicMoritaIso k A r b n).hom := by
  simpa only [cyclicZeroExtendHomologyIso_hom, cyclicMoritaIso_hom] using
    cyclicHomology_zeroExtend_trace k A h n

/-- Generalized matrix trace remains a cyclic-total quasi-isomorphism after any
 independent increase in module-carrier height. Exact native lifting preserves
 the proved column quasi-isomorphisms. -/
theorem cyclicTotalTraceAtHeight_quasiIso (r : ℕ) (b : Fin r) :
    QuasiIso (cyclicTotalTraceAtHeight.{u, v, t} k A r) := by
  apply HomologicalComplex₂.quasiIso_totalMap_of_objwise_firstQuadrant
  intro p
  change QuasiIso (((ModuleCat.uliftFunctor.{t, max u v} k).mapHomologicalComplex
    (ComplexShape.down ℕ)).map ((cyclicBicomplexTrace k A r).f p))
  letI : QuasiIso ((cyclicBicomplexTrace k A r).f p) :=
    cyclicBicomplexTrace_objwise_quasiIso k A r b p
  infer_instance

end ModuleCat.Algebra.Hochschild.Matrix
