/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusLeftTExact
public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckE2Identification
import Mathlib.Tactic

/-!
# The lowest homology of a bounded-below right-derived functor

For an additive left-exact functor `G` and a bounded-below object `A` whose
cohomology vanishes below `q`, the canonical comparison identifies
`Hᑫ(RG A)` with `G(Hᑫ A)`. It is natural in maps of such objects.

The upper truncation induces an isomorphism in degree `q` after right
derivation. The lower truncation then identifies that degree with the native
single-degree computation and the ordinary degree-zero comparison.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Functor

variable {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
variable [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives D]
variable (G : D ⥤ E) [G.Additive]

/-- The upper-truncation inclusion preserves the boundary degree after right derivation. -/
instance rightDerivedPlus_truncLT_homology_isIso (A : DerivedCategory.Plus D) (q : ℤ) :
    IsIso ((DerivedCategory.Plus.homologyFunctor E q).map
      (G.rightDerivedFunctorPlus.map
        (((DerivedCategory.Plus.TStructure.t (C := D)).truncLTι (q + 1)).app A))) := by
  let t := DerivedCategory.Plus.TStructure.t (C := D)
  let T := (G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).mapTriangle.obj
    ((t.triangleLTGE (q + 1)).obj A)
  let H := DerivedCategory.homologyFunctor E 0
  have hT : T ∈ distTriang (DerivedCategory E) :=
    (G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map_distinguished _
      (t.triangleLTGE_distinguished (q + 1) A)
  have hq : IsZero ((H.shift q).obj T.obj₃) := by
    change IsZero ((DerivedCategory.Plus.homologyFunctor E q).obj
      (G.rightDerivedFunctorPlus.obj ((t.truncGE (q + 1)).obj A)))
    exact G.isZero_rightDerivedFunctorPlus_homology_of_lt _ (q + 1) q (by omega)
  have hp : IsZero ((H.shift (q - 1)).obj T.obj₃) := by
    change IsZero ((DerivedCategory.Plus.homologyFunctor E (q - 1)).obj
      (G.rightDerivedFunctorPlus.obj ((t.truncGE (q + 1)).obj A)))
    exact G.isZero_rightDerivedFunctorPlus_homology_of_lt _ (q + 1) (q - 1) (by omega)
  haveI : Epi ((H.shift q).map T.mor₁) :=
    (H.homologySequence_epi_shift_map_mor₁_iff T hT q).2 (hq.eq_zero_of_tgt _)
  haveI : Mono ((H.shift q).map T.mor₁) :=
    (H.homologySequence_mono_shift_map_mor₁_iff T hT (q - 1) q (by omega)).2
      (hp.eq_zero_of_src _)
  change IsIso ((H.shift q).map T.mor₁)
  infer_instance

/-- The boundary-degree comparison for the right-derived upper truncation is natural. -/
def rightDerivedTruncLTHomologyIso (q : ℤ) :
    (DerivedCategory.Plus.TStructure.t (C := D)).truncLT (q + 1) ⋙
        (G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor E q) ≅
      G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor E q :=
  NatIso.ofComponents
    (fun A => asIso ((DerivedCategory.Plus.homologyFunctor E q).map
      (G.rightDerivedFunctorPlus.map
        (((DerivedCategory.Plus.TStructure.t (C := D)).truncLTι (q + 1)).app A))))
    (by
      intro A B f
      let t := DerivedCategory.Plus.TStructure.t (C := D)
      let J := G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor E q
      change J.map ((t.truncLT (q + 1)).map f) ≫
          J.map ((t.truncLTι (q + 1)).app B) =
        J.map ((t.truncLTι (q + 1)).app A) ≫ J.map f
      rw [← J.map_comp, ← J.map_comp]
      exact congrArg J.map ((t.truncLTι (q + 1)).naturality f))

variable [PreservesFiniteLimits G]

/-- Right derivation of the degree-`q` slice computes `G` of its original homology. -/
def rightDerivedSliceZeroIso (A : DerivedCategory.Plus D) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor E q).obj
        (G.rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.cohomologySliceFunctor q).obj A)) ≅
      G.obj ((DerivedCategory.Plus.homologyFunctor D q).obj A) := by
  simpa only [Nat.cast_zero, zero_add] using
    grothendieckIntervalRightDerivedIso G A 0 q ≪≫
      G.rightDerivedZeroIsoSelf.app ((DerivedCategory.Plus.homologyFunctor D q).obj A)

/-- The single-degree computation preserves arbitrary maps of the original objects. -/
theorem rightDerivedSliceZeroIso_hom_naturality
    {A B : DerivedCategory.Plus D} (f : A ⟶ B) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor E q).map
        (G.rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.cohomologySliceFunctor q).map f)) ≫
        (rightDerivedSliceZeroIso G B q).hom =
      (rightDerivedSliceZeroIso G A q).hom ≫
        G.map ((DerivedCategory.Plus.homologyFunctor D q).map f) := by
  let H := DerivedCategory.Plus.homologyFunctor D q
  have h := congrArg
    (fun k => k ≫ (G.rightDerivedZeroIsoSelf.app (H.obj B)).hom)
    (grothendieckIntervalRightDerivedIso_hom_naturality G f 0 q)
  have hz := G.rightDerivedZeroIsoSelf.hom.naturality (H.map f)
  have h' := congrArg (fun k => (grothendieckIntervalRightDerivedIso G A 0 q).hom ≫ k) hz
  simp only [Category.assoc] at h h'
  have z := h.trans h'
  simpa only [rightDerivedSliceZeroIso, Nat.cast_zero, zero_add, Iso.trans_hom,
    Category.assoc] using z

/-- A left-exact functor computes the lowest homology of its bounded-below derived image. -/
def rightDerivedLowestHomologyIso (A : DerivedCategory.Plus D) (q : ℤ) [A.IsGE q] :
    (DerivedCategory.Plus.homologyFunctor E q).obj (G.rightDerivedFunctorPlus.obj A) ≅
      G.obj ((DerivedCategory.Plus.homologyFunctor D q).obj A) := by
  let t := DerivedCategory.Plus.TStructure.t (C := D)
  haveI : t.IsGE ((t.truncLT (q + 1)).obj A) q := inferInstance
  let e := asIso ((t.truncGEπ q).app ((t.truncLT (q + 1)).obj A))
  exact (rightDerivedTruncLTHomologyIso G q).symm.app A ≪≫
    (DerivedCategory.Plus.homologyFunctor E q).mapIso
      (G.rightDerivedFunctorPlus.mapIso e) ≪≫ rightDerivedSliceZeroIso G A q

/-- The lowest-degree comparison is natural without an invertibility hypothesis on the map. -/
theorem rightDerivedLowestHomologyIso_hom_naturality
    {A B : DerivedCategory.Plus D} (f : A ⟶ B) (q : ℤ) [A.IsGE q] [B.IsGE q] :
    (DerivedCategory.Plus.homologyFunctor E q).map (G.rightDerivedFunctorPlus.map f) ≫
        (rightDerivedLowestHomologyIso G B q).hom =
      (rightDerivedLowestHomologyIso G A q).hom ≫
        G.map ((DerivedCategory.Plus.homologyFunctor D q).map f) := by
  let t := DerivedCategory.Plus.TStructure.t (C := D)
  let J := G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor E q
  let e := rightDerivedTruncLTHomologyIso G q
  let πA := (t.truncGEπ q).app ((t.truncLT (q + 1)).obj A)
  let πB := (t.truncGEπ q).app ((t.truncLT (q + 1)).obj B)
  have hπ : (t.truncLT (q + 1)).map f ≫ πB =
      πA ≫ (DerivedCategory.Plus.cohomologySliceFunctor q).map f :=
    (t.truncGEπ q).naturality ((t.truncLT (q + 1)).map f)
  have hJ : J.map ((t.truncLT (q + 1)).map f) ≫ J.map πB =
      J.map πA ≫ J.map ((DerivedCategory.Plus.cohomologySliceFunctor q).map f) := by
    rw [← J.map_comp, ← J.map_comp, hπ]
  dsimp only [rightDerivedLowestHomologyIso, Iso.trans_hom, Functor.mapIso_hom]
  simp only [Category.assoc]
  change J.map f ≫ e.inv.app B ≫ J.map πB ≫ (rightDerivedSliceZeroIso G B q).hom =
    e.inv.app A ≫ J.map πA ≫ (rightDerivedSliceZeroIso G A q).hom ≫
      G.map ((DerivedCategory.Plus.homologyFunctor D q).map f)
  calc
    _ = e.inv.app A ≫ J.map ((t.truncLT (q + 1)).map f) ≫ J.map πB ≫
        (rightDerivedSliceZeroIso G B q).hom := by
      simpa only [Functor.comp_map, Category.assoc] using congrArg
        (fun k => k ≫ J.map πB ≫ (rightDerivedSliceZeroIso G B q).hom)
        (e.inv.naturality f)
    _ = e.inv.app A ≫ J.map πA ≫
        J.map ((DerivedCategory.Plus.cohomologySliceFunctor q).map f) ≫
        (rightDerivedSliceZeroIso G B q).hom := by
      simpa only [Category.assoc] using congrArg
        (fun k => e.inv.app A ≫ k ≫ (rightDerivedSliceZeroIso G B q).hom) hJ
    _ = _ := by rw [rightDerivedSliceZeroIso_hom_naturality G f q]

end CategoryTheory.Functor
