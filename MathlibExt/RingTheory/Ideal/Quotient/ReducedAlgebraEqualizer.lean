/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebra

/-!
# Nilradical reduction and algebra equalizers

Reduction of the equalizer subalgebra injects into the equalizer of the reduced maps.
The residue class of `a` lifts exactly when `f a - g a` is the image of a nilpotent under
the base-linear difference map `f - g`. The image of the source nilradical is taken as a
submodule over the base, not as an ideal of the target. The condition is independent of the
representative, and a nilpotent correction `d` gives the lift represented by `a - d`.
-/

@[expose] public section

open CategoryTheory

namespace CommAlgCat

universe u v

variable {R : Type u} [CommRing R] {A B : CommAlgCat.{v} R} (f g : A ⟶ B)

local notation "Red[" U "]" => (Functor.obj (reductionFunctor R) U : CommAlgCat R)
local notation "EqAlg[" F "," G "]" => CommAlgCat.of R (AlgHom.equalizer (Hom.hom F) (Hom.hom G))
local notation "E" => EqAlg[f,g]
local notation "Q" => EqAlg[reductionMap f,reductionMap g]
local notation "q[" U "]" => Ideal.Quotient.mk (nilradical U)

/-- On the equalizer subalgebra, the original residue map takes values in the reduced equalizer. -/
def equalizerToReduced : E ⟶ Q :=
  ofHom ((((reductionUnit R).app A).hom.comp (AlgHom.equalizer f.hom g.hom).val).codRestrict _
    (fun x ↦ by
      change q[B] (f x.val) = q[B] (g x.val)
      exact congrArg q[B] x.property))

/-- The reduction of the original equalizer maps into the equalizer of the reduced maps. -/
def reductionEqualizerComparison : Red[E] ⟶ Q := by
  letI : IsReduced (A ⧸ nilradical A) := isReduced_reduction A
  letI : IsReduced Q :=
    isReduced_of_injective (AlgHom.equalizer (reductionMap f).hom (reductionMap g).hom).val
      Subtype.val_injective
  exact reductionLift (equalizerToReduced f g)

/-- The comparison sends an original equalizer representative to its residue class in `A`. -/
@[simp]
theorem reductionEqualizerComparison_mk (x : E) :
    (reductionEqualizerComparison f g (q[E] x)).val = q[A] x.val := rfl

/-- Composing the comparison with the reduced equalizer inclusion is the image of the
original equalizer inclusion under reduction. -/
@[reassoc (attr := simp)]
theorem reductionEqualizerComparison_comp_val :
    reductionEqualizerComparison f g ≫
        ofHom (AlgHom.equalizer (reductionMap f).hom (reductionMap g).hom).val =
      reductionMap (ofHom (AlgHom.equalizer f.hom g.hom).val) := by
  apply hom_ext
  apply Ideal.Quotient.algHom_ext
  exact AlgHom.ext fun _ ↦ rfl

/-- Nilpotence of a difference in the ambient algebra implies nilpotence in the equalizer
subalgebra, so the comparison is injective. -/
theorem reductionEqualizerComparison_injective :
    Function.Injective (reductionEqualizerComparison f g) := by
  intro x y h
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hv := congrArg Subtype.val h
  rw [reductionEqualizerComparison_mk, reductionEqualizerComparison_mk] at hv
  obtain ⟨n, hn⟩ := mem_nilradical.mp (Ideal.Quotient.eq.mp hv)
  exact Ideal.Quotient.eq.mpr (mem_nilradical.mpr ⟨n, Subtype.ext hn⟩)

/-- The image of the source nilradical under the base-linear difference of the two maps. -/
def equalizerNilpotentDifferenceImage : Submodule R B :=
  ((nilradical A : Submodule A A).restrictScalars R).map (f.hom.toLinearMap - g.hom.toLinearMap)

/-- An element lies in the difference image exactly when it is the difference of the images
of one nilpotent element. -/
theorem mem_equalizerNilpotentDifferenceImage_iff (b : B) :
    b ∈ equalizerNilpotentDifferenceImage f g ↔ ∃ d : A, IsNilpotent d ∧ f d - g d = b := by
  simp only [equalizerNilpotentDifferenceImage, Submodule.mem_map, Submodule.restrictScalars_mem,
    mem_nilradical, LinearMap.sub_apply]
  rfl

/-- Replacing `a` by another representative of its class changes the discrepancy by an
element in the image of the nilradical under the difference map. -/
theorem equalizerDiscrepancy_sub_mem (a a' : A) (h : q[A] a = q[A] a') :
    (f a - g a) - (f a' - g a') ∈ equalizerNilpotentDifferenceImage f g := by
  refine (mem_equalizerNilpotentDifferenceImage_iff f g _).2
    ⟨a - a', mem_nilradical.mp (Ideal.Quotient.eq.mp h), ?_⟩
  change f.hom (a - a') - g.hom (a - a') = _
  rw [map_sub, map_sub]
  change (f a - f a') - (g a - g a') = _
  abel

/-- Membership of the discrepancy in the difference image is independent of the choice
of representative. -/
theorem equalizerDiscrepancy_mem_iff_of_mk_eq (a a' : A) (h : q[A] a = q[A] a') :
    f a - g a ∈ equalizerNilpotentDifferenceImage f g ↔
      f a' - g a' ∈ equalizerNilpotentDifferenceImage f g := by
  have hdiff := equalizerDiscrepancy_sub_mem f g a a' h
  constructor
  · intro hm
    have hs := (equalizerNilpotentDifferenceImage f g).sub_mem hm hdiff
    rwa [sub_sub_cancel] at hs
  · intro hm
    have hs := (equalizerNilpotentDifferenceImage f g).add_mem hdiff hm
    rwa [sub_add_cancel] at hs

/-- Subtracting a correction with matching discrepancy gives an element of the original
equalizer. -/
def equalizerCorrectedElement (a d : A) (h : f d - g d = f a - g a) : E :=
  ⟨a - d, by
    change f.hom (a - d) = g.hom (a - d)
    rw [map_sub, map_sub]
    change f a - f d = g a - g d
    calc
      f a - f d = (f a - g a) - (f d - g d) + (g a - g d) := by abel
      _ = g a - g d := by rw [h, sub_self, zero_add]⟩

/-- If the correction is nilpotent, the comparison takes the class of the corrected element
back to the original residue class. -/
theorem reductionEqualizerComparison_mk_correctedElement (a d : A)
    (hd : IsNilpotent d) (h : f d - g d = f a - g a) :
    (reductionEqualizerComparison f g (q[E] (equalizerCorrectedElement f g a d h))).val =
      q[A] a := by
  rw [reductionEqualizerComparison_mk]
  change q[A] (a - d) = q[A] a
  rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr hd), sub_zero]

/-- A point of the reduced equalizer lifts exactly when the discrepancy of its representative
lies in the image of the nilradical under the difference map. -/
theorem mem_range_reductionEqualizerComparison_iff (y : Q) (a : A) (hy : y.val = q[A] a) :
    y ∈ Set.range (reductionEqualizerComparison f g) ↔
      f a - g a ∈ equalizerNilpotentDifferenceImage f g := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hv := congrArg Subtype.val hx
    rw [reductionEqualizerComparison_mk, hy] at hv
    refine (mem_equalizerNilpotentDifferenceImage_iff f g _).2
      ⟨a - x.val, mem_nilradical.mp (Ideal.Quotient.eq.mp hv.symm), ?_⟩
    have h := x.property
    change f x.val = g x.val at h
    change f.hom (a - x.val) - g.hom (a - x.val) = _
    rw [map_sub, map_sub]
    change (f a - f x.val) - (g a - g x.val) = _
    rw [h]
    abel
  · intro h
    obtain ⟨d, hd, hdiff⟩ := (mem_equalizerNilpotentDifferenceImage_iff f g _).1 h
    refine ⟨q[E] (equalizerCorrectedElement f g a d hdiff), Subtype.ext ?_⟩
    exact (reductionEqualizerComparison_mk_correctedElement f g a d hd hdiff).trans hy.symm

/-- The comparison is surjective if and only if every nilpotent discrepancy lies in the
image of the source nilradical under the difference map. -/
theorem reductionEqualizerComparison_surjective_iff_discrepancy :
    Function.Surjective (reductionEqualizerComparison f g) ↔
      ∀ a : A, IsNilpotent (f a - g a) → f a - g a ∈ equalizerNilpotentDifferenceImage f g := by
  constructor
  · intro hs a ha
    let y : Q := ⟨q[A] a, by
      change q[B] (f a) = q[B] (g a)
      exact Ideal.Quotient.eq.mpr (mem_nilradical.mpr ha)⟩
    exact (mem_range_reductionEqualizerComparison_iff f g y a rfl).1 (hs y)
  · intro h y
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective y.val
    have hc : q[B] (f a) = q[B] (g a) := by
      change reductionMap f (q[A] a) = reductionMap g (q[A] a)
      rw [ha]
      exact y.property
    exact (mem_range_reductionEqualizerComparison_iff f g y a ha.symm).2
      (h a (mem_nilradical.mp (Ideal.Quotient.eq.mp hc)))

end CommAlgCat
