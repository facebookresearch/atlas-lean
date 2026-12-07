/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.LiftedRankOneCokernel
public import MathlibExt.Algebra.Category.ModuleCat.ConcreteCokernelNaturality

/-!
# Naturality of the lifted free-unit cokernel chart

The actual coefficient square acts through native cokernel maps on the
categorical side and the concrete range-quotient factor on the coefficient
side. Their chart square is proved by the original cokernel projection.
Naturality is not an input, and the coefficient maps may have nonzero kernels.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

variable (R : Type u) [CommRing R]
variable {M N M' N' : ModuleCat.{v} R}

/-- The native categorical factor and the concrete coefficient factor agree under the chart. -/
lemma liftedRankOneCokernelChart_naturality (f : M ⟶ N) (f' : M' ⟶ N')
    (p : M ⟶ M') (q : N ⟶ N') (w : f ≫ q = p ≫ f') :
    cokernel.map ((liftedRankOneHomFunctor R).map f)
        ((liftedRankOneHomFunctor R).map f')
        ((liftedRankOneHomFunctor R).map p) ((liftedRankOneHomFunctor R).map q)
        (by rw [← Functor.map_comp, w, Functor.map_comp]) ≫
      (liftedRankOneCokernelChart R f').hom =
        (liftedRankOneCokernelChart R f).hom ≫
          (liftedRankOneHomFunctor R).map (concreteCokernelMap f f' p q w) := by
  apply (cancel_epi (cokernel.π ((liftedRankOneHomFunctor R).map f))).1
  calc
    cokernel.π ((liftedRankOneHomFunctor R).map f) ≫
        (cokernel.map ((liftedRankOneHomFunctor R).map f)
          ((liftedRankOneHomFunctor R).map f')
          ((liftedRankOneHomFunctor R).map p) ((liftedRankOneHomFunctor R).map q)
          (by rw [← Functor.map_comp, w, Functor.map_comp]) ≫
            (liftedRankOneCokernelChart R f').hom) =
      (liftedRankOneHomFunctor R).map q ≫
        (cokernel.π ((liftedRankOneHomFunctor R).map f') ≫
          (liftedRankOneCokernelChart R f').hom) := by
            simp only [cokernel.map, ← Category.assoc, cokernel.π_desc, Category.assoc]
    _ = (liftedRankOneHomFunctor R).map q ≫
        (liftedRankOneHomFunctor R).map (ModuleCat.cokernelCocone f').π := by
          simpa only [liftedRankOneCokernelCofork, CokernelCofork.map_π] using
            congrArg (fun a => (liftedRankOneHomFunctor R).map q ≫ a)
              (liftedRankOneCokernelChart_π R f')
    _ = (liftedRankOneHomFunctor R).map
        (q ≫ (ModuleCat.cokernelCocone f').π) := (Functor.map_comp _ _ _).symm
    _ = (liftedRankOneHomFunctor R).map
        ((ModuleCat.cokernelCocone f).π ≫ concreteCokernelMap f f' p q w) :=
          congrArg ((liftedRankOneHomFunctor R).map) (concreteCokernelMap_π f f' p q w).symm
    _ = (liftedRankOneHomFunctor R).map (ModuleCat.cokernelCocone f).π ≫
        (liftedRankOneHomFunctor R).map (concreteCokernelMap f f' p q w) :=
          Functor.map_comp _ _ _
    _ = cokernel.π ((liftedRankOneHomFunctor R).map f) ≫
        ((liftedRankOneCokernelChart R f).hom ≫
          (liftedRankOneHomFunctor R).map (concreteCokernelMap f f' p q w)) := by
            simpa only [Category.assoc, liftedRankOneCokernelCofork,
              CokernelCofork.map_π] using
                (congrArg (fun a => a ≫
                  (liftedRankOneHomFunctor R).map (concreteCokernelMap f f' p q w))
                  (liftedRankOneCokernelChart_π R f)).symm

/-- The same square is evaluated in explicit Hom coordinates after its morphism proof. -/
lemma liftedRankOneCokernelChart_naturality_apply (f : M ⟶ N) (f' : M' ⟶ N')
    (p : M ⟶ M') (q : N ⟶ N') (w : f ≫ q = p ≫ f')
    (x : cokernel ((liftedRankOneHomFunctor R).map f)) (a : ULift.{v} R) :
    ((((liftedRankOneCokernelChart R f').hom).hom
      ((cokernel.map ((liftedRankOneHomFunctor R).map f)
        ((liftedRankOneHomFunctor R).map f')
        ((liftedRankOneHomFunctor R).map p) ((liftedRankOneHomFunctor R).map q)
        (by rw [← Functor.map_comp, w, Functor.map_comp])).hom x)).hom a).down =
      (concreteCokernelMap f f' p q w).hom
        (((((liftedRankOneCokernelChart R f).hom).hom x).hom a).down) := by
  have hm := congrArg
    (fun k : cokernel ((liftedRankOneHomFunctor R).map f) ⟶
      (liftedRankOneCokernelCofork R f').pt => ((k.hom x).hom a).down)
    (liftedRankOneCokernelChart_naturality R f f' p q w)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
    liftedRankOneHomFunctor_map_apply] using hm

/-- A projected coefficient reads the mapped original quotient class. -/
lemma liftedRankOneCokernelChart_naturality_π_unit (f : M ⟶ N) (f' : M' ⟶ N')
    (p : M ⟶ M') (q : N ⟶ N') (w : f ≫ q = p ≫ f')
    (h : (liftedRankOneHomFunctor R).obj N) :
    ((((liftedRankOneCokernelChart R f').hom).hom
      ((cokernel.map ((liftedRankOneHomFunctor R).map f)
        ((liftedRankOneHomFunctor R).map f')
        ((liftedRankOneHomFunctor R).map p) ((liftedRankOneHomFunctor R).map q)
        (by rw [← Functor.map_comp, w, Functor.map_comp])).hom
          ((cokernel.π ((liftedRankOneHomFunctor R).map f)).hom h))).hom
            (ULift.up (1 : R))).down =
      f'.hom.range.mkQ (q.hom ((h.hom (ULift.up (1 : R))).down)) := by
  have hn := liftedRankOneCokernelChart_naturality_apply R f f' p q w
    ((cokernel.π ((liftedRankOneHomFunctor R).map f)).hom h) (ULift.up (1 : R))
  have hpoint := liftedRankOneCokernelChart_π_unit R f h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hpoint
  rw [hpoint, concreteCokernelMap_apply_mkQ] at hn
  exact hn

end ModuleCat
