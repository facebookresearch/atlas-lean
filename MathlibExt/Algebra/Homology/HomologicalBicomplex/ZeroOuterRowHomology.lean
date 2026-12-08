/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalBicomplex.ZeroOuterTotal
public import MathlibExt.CategoryTheory.Limits.CofanFiniteSupport
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.QuasiIso
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Finite row coordinates for homology of a zero-outer total

Only rows through degree `n + 1` affect native homology in degree `n`.
Their finite coproduct maps isomorphically to the actual total in the
three relevant complex degrees. The induced homology map is therefore
invertible, and finite coproduct preservation supplies the homology-row
cofan. No infinite coproduct preservation by homology is required.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasColimitsOfShape (Discrete ℕ) C]
  (B : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
  (hB : ∀ p p' : ℕ, B.d p p' = 0)

local instance : HasFiniteBiproducts C := CategoryTheory.Abelian.hasFiniteBiproducts

/-- A signed row has zero native homology below its actual support. -/
theorem totalRow_homology_isZero_of_lt (p n : ℕ) (h : n < p) :
    IsZero ((B.totalRow p).homology n) := by
  have hX := B.totalRow_isZero_X p n h
  have hC := IsZero.of_mono ((B.totalRow p).iCycles n) hX
  exact IsZero.of_epi ((B.totalRow p).homologyπ n) hC

/-- The finite initial family of native signed rows. -/
abbrev finiteTotalRows (k : ℕ) : Fin (k + 1) → ChainComplex C ℕ :=
  fun i => B.totalRow i.1

/-- The actual map from the finite row coproduct to the total complex. -/
def zeroOuterFiniteRowsMap (k : ℕ) :
    biproduct (finiteTotalRows B k) ⟶ B.total (ComplexShape.down ℕ) :=
  biproduct.desc (fun i => zeroOuterRowInclusion B hB i.1)

/-- The finite row inclusions give a colimit cofan in every degree they cover. -/
def zeroOuterFiniteDegreeRowsIsColimit (k m : ℕ) (hm : m ≤ k) :
    IsColimit (Cofan.mk ((B.total (ComplexShape.down ℕ)).X m)
      (fun i : Fin (k + 1) => (zeroOuterRowInclusion B hB i.1).f m)) := by
  have hAll := isColimitCofanMkObjOfIsColimit
    (HomologicalComplex.eval C (ComplexShape.down ℕ) m)
    (fun p : ℕ => B.totalRow p) (zeroOuterRowInclusion B hB)
    (zeroOuterRowsCofanIsColimit B hB)
  exact Cofan.IsColimit.restrictFin (fun p : ℕ => (B.totalRow p).X m) hAll (k + 1)
    (fun p hp => B.totalRow_isZero_X p m (by omega))

/-- The actual finite-row map is invertible in each covered complex degree. -/
theorem zeroOuterFiniteRowsMap_f_isIso (k m : ℕ) (hm : m ≤ k) :
    IsIso ((zeroOuterFiniteRowsMap B hB k).f m) := by
  let A := finiteTotalRows B k
  have hSource := isColimitCofanMkObjOfIsColimit
    (HomologicalComplex.eval C (ComplexShape.down ℕ) m) A
    (biproduct.ι A) (biproduct.isColimit A)
  let hTarget := zeroOuterFiniteDegreeRowsIsColimit B hB k m hm
  let e := hSource.coconePointUniqueUpToIso hTarget
  have he : (zeroOuterFiniteRowsMap B hB k).f m = e.hom := by
    apply hSource.hom_ext
    intro ⟨i⟩
    have hi := HomologicalComplex.congr_hom
      (biproduct.ι_desc A (fun i => zeroOuterRowInclusion B hB i.1) i) m
    exact hi.trans
      (IsColimit.comp_coconePointUniqueUpToIso_hom hSource hTarget ⟨i⟩).symm
  rw [he]
  infer_instance

/-- Rows through `n + 1` induce the actual isomorphism on native degree-`n` homology. -/
theorem zeroOuterFiniteRowsMap_homology_isIso (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (zeroOuterFiniteRowsMap B hB (n + 1)) n) := by
  let i := zeroOuterFiniteRowsMap B hB (n + 1)
  letI : IsIso (i.f (n + 1)) := zeroOuterFiniteRowsMap_f_isIso B hB (n + 1) (n + 1) le_rfl
  letI : IsIso (i.f n) := zeroOuterFiniteRowsMap_f_isIso B hB (n + 1) n (by omega)
  letI : IsIso (i.f ((ComplexShape.down ℕ).next n)) := by
    apply zeroOuterFiniteRowsMap_f_isIso B hB (n + 1)
    cases n with
    | zero => change 0 ≤ 1; omega
    | succ n => change n ≤ n + 2; omega
  let φ := (HomologicalComplex.shortComplexFunctor C (ComplexShape.down ℕ) n).map i
  letI : IsIso φ := ShortComplex.isIso_of_isIso φ
  change IsIso (ShortComplex.homologyMap φ)
  infer_instance

/-- The finite signed-row homology cofan has the actual total homology as its point. -/
def zeroOuterFiniteRowHomologyCofan (n : ℕ) :
    Cofan (fun i : Fin (n + 2) => (B.totalRow i.1).homology n) :=
  Cofan.mk ((B.total (ComplexShape.down ℕ)).homology n)
    (fun i => HomologicalComplex.homologyMap (zeroOuterRowInclusion B hB i.1) n)

/-- Native finite coproduct preservation and the three-degree comparison prove its universal property. -/
def zeroOuterFiniteRowHomologyCofanIsColimit (n : ℕ) :
    IsColimit (zeroOuterFiniteRowHomologyCofan B hB n) := by
  let A := finiteTotalRows B (n + 1)
  let H := HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n
  have hSource := isColimitCofanMkObjOfIsColimit H A (biproduct.ι A)
    (biproduct.isColimit A)
  let i := zeroOuterFiniteRowsMap B hB (n + 1)
  letI : IsIso (HomologicalComplex.homologyMap i n) :=
    zeroOuterFiniteRowsMap_homology_isIso B hB n
  let e := asIso (HomologicalComplex.homologyMap i n)
  refine IsColimit.ofIsoColimit hSource (Cocone.ext e ?_)
  intro ⟨p⟩
  change H.map (biproduct.ι A p) ≫ H.map i =
    H.map (zeroOuterRowInclusion B hB p.1)
  rw [← H.map_comp, biproduct.ι_desc]

end HomologicalComplex₂
