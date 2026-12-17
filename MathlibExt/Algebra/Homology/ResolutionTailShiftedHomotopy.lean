/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.ShiftedResolutionHomotopy
public import MathlibExt.Algebra.Homology.TotalHomotopy
public import MathlibExt.Algebra.Homology.TotalHomotopyNaturality
public import Mathlib.Algebra.Homology.Opposite

/-!
# Shifted product-tail homotopies from the original resolution homotopy

The original homotopy after flipping is cut at p in the source and p+1
in the target. Its components retain their original integer horizontal
degree. Totalization uses the native signed total-homotopy construction,
including the two total-flip sigma factors and the flipped epsilon.
-/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

noncomputable section

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ)}
  {f g : K ⟶ L}

/-- The original bicomplex map restricted by the actual resolution-tail
functor. -/
def resolutionTailHom (f : K ⟶ L) (p : ℤ) :
    K.resolutionTail p ⟶ L.resolutionTail p :=
  (((((ComplexShape.embeddingUpIntGE p).op.restrictionFunctor C) ⋙
      ((ComplexShape.embeddingUpIntGE p).op.extendFunctor C)).mapHomologicalComplex
        (ComplexShape.down ℤ))).map f

private theorem resolutionTailHom_projection (f : K ⟶ L) (p : ℤ) :
    K.resolutionTailProjection p ≫ resolutionTailHom f p =
      f ≫ L.resolutionTailProjection p := by
  ext q
  exact HomologicalComplex.πStupidTrunc_naturality (f.f q)
    (ComplexShape.embeddingUpIntGE p).op

/-- Original degree-zero comparison maps commute with the actual tail cuts. -/
theorem resolutionTailHom_cut_naturality
    (f : K ⟶ L) (p b : ℤ) (hpb : p ≤ b) :
    K.resolutionTailMap p b hpb ≫ resolutionTailHom f b =
      resolutionTailHom f p ≫ L.resolutionTailMap p b hpb := by
  apply (cancel_epi (K.resolutionTailProjection p)).1
  calc
    K.resolutionTailProjection p ≫
        (K.resolutionTailMap p b hpb ≫ resolutionTailHom f b) =
      f ≫ L.resolutionTailProjection b := by
        rw [← Category.assoc, K.resolutionTailProjection_map,
          resolutionTailHom_projection]
    _ = K.resolutionTailProjection p ≫
        (resolutionTailHom f p ≫ L.resolutionTailMap p b hpb) := by
        rw [← Category.assoc, resolutionTailHom_projection,
          Category.assoc, L.resolutionTailProjection_map]

/-- The actual comparison of the adjacent resolution tails. -/
def resolutionTailShiftHom (f : K ⟶ L) (p : ℤ) :
    K.resolutionTail p ⟶ L.resolutionTail (p + 1) :=
  resolutionTailHom f p ≫ L.resolutionTailMap p (p + 1) (by omega)

private theorem resolutionTailShiftHom_f (f : K ⟶ L) (p q : ℤ) :
    (resolutionTailShiftHom f p).f q =
      HomologicalComplex.resolutionStupidTruncShiftMap (f.f q) p := rfl

private theorem resolutionTailShiftHom_projection (f : K ⟶ L) (p : ℤ) :
    K.resolutionTailProjection p ≫ resolutionTailShiftHom f p =
      f ≫ L.resolutionTailProjection (p + 1) := by
  rw [resolutionTailShiftHom, ← Category.assoc, resolutionTailHom_projection,
    Category.assoc, L.resolutionTailProjection_map]

/-- Adjacent tail comparisons retain both original later-cut projections. -/
theorem resolutionTailShiftHom_cut_naturality
    (f : K ⟶ L) (p b : ℤ) (hpb : p ≤ b) :
    K.resolutionTailMap p b hpb ≫ resolutionTailShiftHom f b =
      resolutionTailShiftHom f p ≫
        L.resolutionTailMap (p + 1) (b + 1) (by omega) := by
  apply (cancel_epi (K.resolutionTailProjection p)).1
  calc
    K.resolutionTailProjection p ≫
        (K.resolutionTailMap p b hpb ≫ resolutionTailShiftHom f b) =
      f ≫ L.resolutionTailProjection (b + 1) := by
        rw [← Category.assoc, K.resolutionTailProjection_map,
          resolutionTailShiftHom_projection]
    _ = K.resolutionTailProjection p ≫
        (resolutionTailShiftHom f p ≫
          L.resolutionTailMap (p + 1) (b + 1) (by omega)) := by
        rw [← Category.assoc, resolutionTailShiftHom_projection,
          Category.assoc, L.resolutionTailProjection_map]

private def homotopyColumn (h : Homotopy (flipMap f) (flipMap g)) (q : ℤ) :
    Homotopy (f.f q) (g.f q) where
  hom r r' := (h.hom r r').f q
  zero r r' hrr := congrArg (fun m => m.f q) (h.zero r r' hrr)
  comm r := by
    have hr : (ComplexShape.down ℤ).Rel r (r - 1) := by change r - 1 + 1 = r; omega
    have hr' : (ComplexShape.down ℤ).Rel (r + 1) r := by change r + 1 = r + 1; rfl
    have hc := congrArg (fun m => m.f q) (h.comm r)
    rw [dNext_eq _ hr, prevD_eq _ hr'] at hc ⊢
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.add_f,
      flipMap, HomologicalComplex₂.flip] using hc

/-- The actual flipped homotopy between the adjacent cut comparisons.
The shifted cut is earned from the original homotopy components. -/
def resolutionTailShiftHomotopyFlip
    (h : Homotopy (flipMap f) (flipMap g)) (p : ℤ) :
    Homotopy (flipMap (resolutionTailShiftHom f p))
      (flipMap (resolutionTailShiftHom g p)) where
  hom r r' :=
    { f := fun q => ((homotopyColumn h q).resolutionStupidTruncShift p).hom r r'
      comm' q q' _ := by
        have hc : ∀ i j : ℤ,
            (K.d q q').f i ≫ (homotopyColumn h q').hom i j =
              (homotopyColumn h q).hom i j ≫ (L.d q q').f j :=
          fun i j => ((h.hom i j).comm q q').symm
        exact ((homotopyColumn h q).resolutionStupidTruncShift_naturality
          (homotopyColumn h q') (K.d q q') (L.d q q') hc p r r').symm }
  zero r r' hrr := by
    ext q
    exact ((homotopyColumn h q).resolutionStupidTruncShift p).zero r r' hrr
  comm r := by
    ext q
    have hc := ((homotopyColumn h q).resolutionStupidTruncShift p).comm r
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.add_f,
      flipMap, HomologicalComplex₂.flip, resolutionTailShiftHom_f,
      dNext, prevD] using hc

/-- Both cut edges remain compatible before totalization; this identity
retains the original homotopy and the actual cut maps. -/
theorem resolutionTailShiftHomotopyFlip_cut_naturality
    (h : Homotopy (flipMap f) (flipMap g)) (p b : ℤ) (hpb : p ≤ b) (r r' : ℤ) :
    (flipMap (K.resolutionTailMap p b hpb)).f r ≫
        (resolutionTailShiftHomotopyFlip h b).hom r r' =
      (resolutionTailShiftHomotopyFlip h p).hom r r' ≫
        (flipMap (L.resolutionTailMap (p + 1) (b + 1) (by omega))).f r' := by
  ext q
  exact ((homotopyColumn h q).resolutionStupidTruncShift_cut_naturality
    p b hpb r r').symm

variable [K.HasTotal (ComplexShape.down ℤ)] [L.HasTotal (ComplexShape.down ℤ)]

/-- Native totalization of the actual shifted homotopy preserves its
epsilon and both total-flip sigma factors. -/
def resolutionTailShiftTotalHomotopy
    (h : Homotopy (flipMap f) (flipMap g)) (p : ℤ) :
    letI := K.hasTotal_resolutionTail p
    letI := L.hasTotal_resolutionTail (p + 1)
    Homotopy (total.map (resolutionTailShiftHom f p) (ComplexShape.down ℤ))
      (total.map (resolutionTailShiftHom g p) (ComplexShape.down ℤ)) := by
  letI := K.hasTotal_resolutionTail p
  letI := L.hasTotal_resolutionTail (p + 1)
  exact totalMapHomotopy₂ (c := ComplexShape.down ℤ)
    (resolutionTailShiftHomotopyFlip h p)

/-- The upper and lower cut maps remain compatible with the actual signed
total homotopy. Both native total-flip factors and epsilon are retained. -/
theorem resolutionTailShiftTotalHomotopy_cut_naturality
    (h : Homotopy (flipMap f) (flipMap g)) (p b : ℤ) (hpb : p ≤ b) (n m : ℤ) :
    letI := K.hasTotal_resolutionTail p
    letI := K.hasTotal_resolutionTail b
    letI := L.hasTotal_resolutionTail (p + 1)
    letI := L.hasTotal_resolutionTail (b + 1)
    (total.map (K.resolutionTailMap p b hpb) (ComplexShape.down ℤ)).f n ≫
        (resolutionTailShiftTotalHomotopy h b).hom n m =
      (resolutionTailShiftTotalHomotopy h p).hom n m ≫
        (total.map (L.resolutionTailMap (p + 1) (b + 1) (by omega))
          (ComplexShape.down ℤ)).f m := by
  letI := K.hasTotal_resolutionTail p
  letI := K.hasTotal_resolutionTail b
  letI := L.hasTotal_resolutionTail (p + 1)
  letI := L.hasTotal_resolutionTail (b + 1)
  exact totalMapHomotopy₂_hom_naturality
    (resolutionTailShiftHomotopyFlip h p) (resolutionTailShiftHomotopyFlip h b)
    (K.resolutionTailMap p b hpb)
    (L.resolutionTailMap (p + 1) (b + 1) (by omega))
    (fun i j => resolutionTailShiftHomotopyFlip_cut_naturality h p b hpb i j)
    n m

end

end HomologicalComplex₂
