/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.Matrix.CyclicMorita
public import Mathlib.Data.Matrix.Basic

/-!
# Naturality of cyclic Morita trace

Let k be a commutative ring and A,B possibly noncommutative unital k-algebras.
Entrywise algebra maps commute with the closed-cycle generalized trace, its
bicomplex map and its cyclic-total map. For positive finite matrix rank, the earned
cyclic Morita isomorphisms and their inverses satisfy the resulting naturality square.
Independent algebra carrier universes are handled by the existing native lifts to
common module-carrier height.
-/

@[expose] public section
noncomputable section

open CategoryTheory HomologicalComplex
open scoped TensorProduct

universe u v w t

namespace ModuleCat.Algebra.Hochschild.Matrix

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]

section SameHeight

variable {B : Type v} [Ring B] [Algebra k B]

/-- Entrywise unital algebra maps commute with generalized trace on every cyclic
 bicomplex cell. The equation also holds at the empty matrix stage. -/
@[reassoc]
theorem cyclicBicomplexTrace_naturality (f : A →ₐ[k] B) (r : ℕ) :
    NonUnital.cyclicBicomplexHom (f.mapMatrix (m := Fin r)).toNonUnitalAlgHom ≫
        cyclicBicomplexTrace k B r =
      cyclicBicomplexTrace k A r ≫ NonUnital.cyclicBicomplexHom f.toNonUnitalAlgHom := by
  apply HomologicalComplex.hom_ext
  intro p
  apply HomologicalComplex.hom_ext
  intro q
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    NonUnital.cyclicBicomplexHom_f_f, cyclicBicomplexTrace_f_f,
    cyclicBicomplexTrace_f_f, NonUnital.cyclicBicomplexHom_f_f]
  apply ModuleCat.hom_ext
  change (generalizedTrace k (Fin r) q).comp
      (TensorPower.consLevelMap (f.mapMatrix (m := Fin r)).toLinearMap q) =
    (TensorPower.consLevelMap f.toLinearMap q).comp (generalizedTrace k (Fin r) q)
  exact (generalizedTrace_naturality k (Fin r) q f.toLinearMap f.toLinearMap).symm

/-- Totalization preserves the actual entrywise-map/generalized-trace square. -/
@[reassoc]
theorem cyclicTotalTrace_naturality (f : A →ₐ[k] B) (r : ℕ) :
    NonUnital.cyclicTotalHom (f.mapMatrix (m := Fin r)).toNonUnitalAlgHom ≫
        cyclicTotalTrace k B r =
      cyclicTotalTrace k A r ≫ NonUnital.cyclicTotalHom f.toNonUnitalAlgHom := by
  change HomologicalComplex₂.total.map
      (NonUnital.cyclicBicomplexHom (f.mapMatrix (m := Fin r)).toNonUnitalAlgHom)
      (ComplexShape.down ℕ) ≫
      HomologicalComplex₂.total.map (cyclicBicomplexTrace k B r) (ComplexShape.down ℕ) =
    HomologicalComplex₂.total.map (cyclicBicomplexTrace k A r) (ComplexShape.down ℕ) ≫
      HomologicalComplex₂.total.map (NonUnital.cyclicBicomplexHom f.toNonUnitalAlgHom)
        (ComplexShape.down ℕ)
  rw [← HomologicalComplex₂.total.map_comp, ← HomologicalComplex₂.total.map_comp,
    cyclicBicomplexTrace_naturality]

/-- Cyclic homology of the total maps gives the generalized-trace naturality square. -/
@[reassoc]
theorem cyclicHomologyTrace_naturality (f : A →ₐ[k] B) (r n : ℕ) :
    NonUnital.cyclicHomologyMap (f.mapMatrix (m := Fin r)).toNonUnitalAlgHom n ≫
        cyclicHomologyTrace k B r n =
      cyclicHomologyTrace k A r n ≫ NonUnital.cyclicHomologyMap f.toNonUnitalAlgHom n := by
  change homologyMap (NonUnital.cyclicTotalHom
      (f.mapMatrix (m := Fin r)).toNonUnitalAlgHom) n ≫
      homologyMap (cyclicTotalTrace k B r) n =
    homologyMap (cyclicTotalTrace k A r) n ≫
      homologyMap (NonUnital.cyclicTotalHom f.toNonUnitalAlgHom) n
  rw [← homologyMap_comp, ← homologyMap_comp, cyclicTotalTrace_naturality]

/-- The earned cyclic Morita isomorphism is natural for entrywise unital algebra maps. -/
@[reassoc]
theorem cyclicMoritaIso_naturality (f : A →ₐ[k] B) (r : ℕ) (b : Fin r) (n : ℕ) :
    NonUnital.cyclicHomologyMap (f.mapMatrix (m := Fin r)).toNonUnitalAlgHom n ≫
        (cyclicMoritaIso k B r b n).hom =
      (cyclicMoritaIso k A r b n).hom ≫
        NonUnital.cyclicHomologyMap f.toNonUnitalAlgHom n := by
  simpa only [cyclicMoritaIso_hom] using cyclicHomologyTrace_naturality k A f r n

/-- Inverting the earned Morita isomorphisms reverses the same naturality square. -/
@[reassoc]
theorem cyclicMoritaIso_inv_naturality (f : A →ₐ[k] B) (r : ℕ) (b : Fin r) (n : ℕ) :
    (cyclicMoritaIso k A r b n).inv ≫
        NonUnital.cyclicHomologyMap (f.mapMatrix (m := Fin r)).toNonUnitalAlgHom n =
      NonUnital.cyclicHomologyMap f.toNonUnitalAlgHom n ≫
        (cyclicMoritaIso k B r b n).inv := by
  apply (cancel_mono (cyclicMoritaIso k B r b n).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [cyclicMoritaIso_naturality, Iso.inv_hom_id_assoc]

end SameHeight

section IndependentHeights

variable {B : Type w} [Ring B] [Algebra k B]

/-- The algebra-map/trace square holds in common module height max(u,v,w), with
 A and B in independent algebra-carrier universes. -/
@[reassoc]
theorem cyclicBicomplexTrace_map_naturality (f : A →ₐ[k] B) (r : ℕ) :
    NonUnital.cyclicBicomplexMap (f.mapMatrix (m := Fin r)).toNonUnitalAlgHom ≫
        cyclicBicomplexTraceAtHeight.{u, w, v} k B r =
      cyclicBicomplexTraceAtHeight.{u, v, w} k A r ≫
        NonUnital.cyclicBicomplexMap f.toNonUnitalAlgHom := by
  apply HomologicalComplex.hom_ext
  intro p
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rcases x with ⟨x⟩
  change ULift.up (generalizedTrace k (Fin r) q
      (TensorPower.consLevelMap (f.mapMatrix (m := Fin r)).toLinearMap q x)) =
    ULift.up (TensorPower.consLevelMap f.toLinearMap q (generalizedTrace k (Fin r) q x))
  apply ULift.ext
  exact (LinearMap.congr_fun
    (generalizedTrace_naturality k (Fin r) q f.toLinearMap f.toLinearMap) x).symm

/-- Native totalization preserves the independent-height entrywise-map/trace square. -/
@[reassoc]
theorem cyclicTotalTrace_map_naturality (f : A →ₐ[k] B) (r : ℕ) :
    HomologicalComplex₂.total.map
        (NonUnital.cyclicBicomplexMap (f.mapMatrix (m := Fin r)).toNonUnitalAlgHom)
        (ComplexShape.down ℕ) ≫ cyclicTotalTraceAtHeight.{u, w, v} k B r =
      cyclicTotalTraceAtHeight.{u, v, w} k A r ≫ HomologicalComplex₂.total.map
        (NonUnital.cyclicBicomplexMap f.toNonUnitalAlgHom) (ComplexShape.down ℕ) := by
  change HomologicalComplex₂.total.map
      (NonUnital.cyclicBicomplexMap (f.mapMatrix (m := Fin r)).toNonUnitalAlgHom)
      (ComplexShape.down ℕ) ≫
      HomologicalComplex₂.total.map (cyclicBicomplexTraceAtHeight.{u, w, v} k B r)
        (ComplexShape.down ℕ) =
    HomologicalComplex₂.total.map (cyclicBicomplexTraceAtHeight.{u, v, w} k A r)
      (ComplexShape.down ℕ) ≫
      HomologicalComplex₂.total.map (NonUnital.cyclicBicomplexMap f.toNonUnitalAlgHom)
        (ComplexShape.down ℕ)
  rw [← HomologicalComplex₂.total.map_comp, ← HomologicalComplex₂.total.map_comp,
    cyclicBicomplexTrace_map_naturality]

end IndependentHeights

/-- The proved positive-rank trace quasi-isomorphism gives a cyclic Morita isomorphism
 at every independent extra module-carrier height t. -/
def cyclicMoritaIsoAtHeight (r : ℕ) (b : Fin r) (n : ℕ) :
    let U := ModuleCat.uliftFunctor.{t, max u v} k
    ((((U.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj
          (NonUnital.cyclicBicomplex k (Matrix (Fin r) (Fin r) A))).total
            (ComplexShape.down ℕ)).homology n ≅
      ((((U.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (NonUnital.cyclicBicomplex k A)).total
          (ComplexShape.down ℕ)).homology n := by
  letI : QuasiIso (cyclicTotalTraceAtHeight.{u, v, t} k A r) :=
    cyclicTotalTraceAtHeight_quasiIso k A r b
  exact isoOfQuasiIsoAt (cyclicTotalTraceAtHeight.{u, v, t} k A r) n

/-- The lifted Morita isomorphism is induced by the actual lifted generalized trace. -/
@[simp]
theorem cyclicMoritaIsoAtHeight_hom (r : ℕ) (b : Fin r) (n : ℕ) :
    (cyclicMoritaIsoAtHeight.{u, v, t} k A r b n).hom =
      homologyMap (cyclicTotalTraceAtHeight.{u, v, t} k A r) n := rfl

section IndependentHomology

variable {B : Type w} [Ring B] [Algebra k B]

/-- In common module height, the earned cyclic Morita isomorphisms are natural for
 unital algebra maps between independent algebra-carrier universes. -/
@[reassoc]
theorem cyclicMoritaIsoAtHeight_naturality (f : A →ₐ[k] B) (r : ℕ) (b : Fin r) (n : ℕ) :
    homologyMap (HomologicalComplex₂.total.map
        (NonUnital.cyclicBicomplexMap (f.mapMatrix (m := Fin r)).toNonUnitalAlgHom)
        (ComplexShape.down ℕ)) n ≫ (cyclicMoritaIsoAtHeight.{u, w, v} k B r b n).hom =
      (cyclicMoritaIsoAtHeight.{u, v, w} k A r b n).hom ≫
        homologyMap (HomologicalComplex₂.total.map
          (NonUnital.cyclicBicomplexMap f.toNonUnitalAlgHom) (ComplexShape.down ℕ)) n := by
  rw [cyclicMoritaIsoAtHeight_hom, cyclicMoritaIsoAtHeight_hom,
    ← homologyMap_comp, ← homologyMap_comp, cyclicTotalTrace_map_naturality]

end IndependentHomology

end ModuleCat.Algebra.Hochschild.Matrix
