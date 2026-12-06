/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebraPullback

/-!
# Two-sided obstruction to lifting a reduced pullback pair

A compatible pair of residue classes represented by `a` and `b` lifts precisely when
`f a - g b` belongs to the sum of the images of the two nilradicals. These images are
submodules over the common base ring; they need not be ideals of the target algebra.
The discrepancy modulo this sum is independent of the representatives.
-/

@[expose] public section

open CategoryTheory

namespace CommAlgCat

universe u v

variable {R : Type u} [CommRing R] {A B C : CommAlgCat.{v} R} (f : A ⟶ C) (g : B ⟶ C)

local notation "Pull[" f "," g "]" => CommAlgCat.of R (AlgHom.pullback (Hom.hom f) (Hom.hom g))
local notation "P" => Pull[f,g]
local notation "Q" => Pull[reductionMap f,reductionMap g]
local notation "q[" X "]" => Ideal.Quotient.mk (nilradical X)

/-- The sum in the target of the images of the nilradicals of the two source algebras,
regarded as submodules over the common base. -/
def pullbackNilpotentImageSum : Submodule R C :=
  ((nilradical A : Submodule A A).restrictScalars R).map f.hom.toLinearMap ⊔
    ((nilradical B : Submodule B B).restrictScalars R).map g.hom.toLinearMap

/-- A target element belongs to the sum exactly when it is the sum of images of
nilpotent elements from the two source algebras. -/
theorem mem_pullbackNilpotentImageSum_iff (c : C) :
    c ∈ pullbackNilpotentImageSum f g ↔
      ∃ d : A, IsNilpotent d ∧ ∃ e : B, IsNilpotent e ∧ f d + g e = c := by
  constructor
  · intro h
    obtain ⟨_, hx, _, hy, hsum⟩ := Submodule.mem_sup.mp h
    obtain ⟨d, hd, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨e, he, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨d, mem_nilradical.mp hd, e, mem_nilradical.mp he, hsum⟩
  · rintro ⟨d, hd, e, he, hsum⟩
    exact Submodule.mem_sup.mpr ⟨f d, Submodule.mem_map.mpr ⟨d, mem_nilradical.mpr hd, rfl⟩,
      g e, Submodule.mem_map.mpr ⟨e, mem_nilradical.mpr he, rfl⟩, hsum⟩

/-- Changing either representative within its nilradical class changes the discrepancy
by an element of the sum of the two nilradical images. -/
theorem pullbackDiscrepancy_sub_mem (a a' : A) (b b' : B)
    (ha : q[A] a = q[A] a') (hb : q[B] b = q[B] b') :
    (f a - g b) - (f a' - g b') ∈ pullbackNilpotentImageSum f g := by
  refine (mem_pullbackNilpotentImageSum_iff f g _).2
    ⟨a - a', mem_nilradical.mp (Ideal.Quotient.eq.mp ha),
      b' - b, mem_nilradical.mp (Ideal.Quotient.eq.mp hb.symm), ?_⟩
  change f.hom (a - a') + g.hom (b' - b) = _
  rw [map_sub, map_sub]
  change f a - f a' + (g b' - g b) = _
  abel

/-- Membership of the discrepancy in the sum of the two images depends only on the two
residue classes. -/
theorem pullbackDiscrepancy_mem_iff_of_mk_eq (a a' : A) (b b' : B)
    (ha : q[A] a = q[A] a') (hb : q[B] b = q[B] b') :
    f a - g b ∈ pullbackNilpotentImageSum f g ↔ f a' - g b' ∈ pullbackNilpotentImageSum f g := by
  have h := pullbackDiscrepancy_sub_mem f g a a' b b' ha hb
  constructor
  · intro hm
    have hs := (pullbackNilpotentImageSum f g).sub_mem hm h
    rwa [sub_sub_cancel] at hs
  · intro hm
    have hs := (pullbackNilpotentImageSum f g).add_mem h hm
    rwa [sub_add_cancel] at hs

/-- When `f d + g e = f a - g b`, subtracting `d` on the left and adding `e` on the right
gives an original compatible pair. -/
def pullbackCorrectedPair (a d : A) (b e : B) (h : f d + g e = f a - g b) : P :=
  ⟨(a - d, b + e), by
    change f.hom (a - d) = g.hom (b + e)
    rw [map_sub, map_add]
    change f a - f d = g b + g e
    calc
      f a - f d = (f a - g b) - f d + g b := by abel
      _ = g b + g e := by rw [← h]; abel⟩

/-- If both corrections are nilpotent, the class of the corrected pair maps to the
original pair of residue classes under the actual reduction comparison. -/
theorem reductionPullbackComparison_mk_correctedPair (a d : A) (b e : B)
    (hd : IsNilpotent d) (he : IsNilpotent e) (h : f d + g e = f a - g b) :
    (reductionPullbackComparison f g (q[P] (pullbackCorrectedPair f g a d b e h))).val =
      (q[A] a, q[B] b) := by
  rw [reductionPullbackComparison_mk]
  apply Prod.ext
  · change q[A] (a - d) = q[A] a
    rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr hd), sub_zero]
  · change q[B] (b + e) = q[B] b
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr he), add_zero]

/-- A compatible residue pair is in the image of reduction of the original pullback if
and only if the discrepancy of its representatives belongs to the sum of the two images. -/
theorem mem_range_reductionPullbackComparison_iff (y : Q) (a : A) (b : B)
    (hy : y.val = (q[A] a, q[B] b)) :
    y ∈ Set.range (reductionPullbackComparison f g) ↔
      f a - g b ∈ pullbackNilpotentImageSum f g := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hv := congrArg Subtype.val hx
    rw [reductionPullbackComparison_mk, hy] at hv
    refine (mem_pullbackNilpotentImageSum_iff f g _).2
      ⟨a - x.val.1, mem_nilradical.mp (Ideal.Quotient.eq.mp (congrArg Prod.fst hv).symm),
        x.val.2 - b, mem_nilradical.mp (Ideal.Quotient.eq.mp (congrArg Prod.snd hv)), ?_⟩
    have hcompat : f x.val.1 = g x.val.2 := x.property
    change f.hom (a - x.val.1) + g.hom (x.val.2 - b) = _
    rw [map_sub, map_sub]
    change f a - f x.val.1 + (g x.val.2 - g b) = _
    rw [hcompat]
    abel
  · intro h
    obtain ⟨d, hd, e, he, hsum⟩ := (mem_pullbackNilpotentImageSum_iff f g _).1 h
    refine ⟨q[P] (pullbackCorrectedPair f g a d b e hsum), Subtype.ext ?_⟩
    exact (reductionPullbackComparison_mk_correctedPair f g a d b e hd he hsum).trans hy.symm

/-- The comparison is surjective exactly when every nilpotent discrepancy of two original
elements belongs to the sum of the images of the source nilradicals. -/
theorem reductionPullbackComparison_surjective_iff_discrepancy :
    Function.Surjective (reductionPullbackComparison f g) ↔
      ∀ (a : A) (b : B), IsNilpotent (f a - g b) →
        f a - g b ∈ pullbackNilpotentImageSum f g := by
  constructor
  · intro hs a b hab
    let y : Q := ⟨(q[A] a, q[B] b), by
      change q[C] (f a) = q[C] (g b)
      exact Ideal.Quotient.eq.mpr (mem_nilradical.mpr hab)⟩
    exact (mem_range_reductionPullbackComparison_iff f g y a b rfl).1 (hs y)
  · intro h y
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective y.val.1
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective y.val.2
    have hc : q[C] (f a) = q[C] (g b) := by
      change reductionMap f (q[A] a) = reductionMap g (q[B] b)
      rw [ha, hb]
      exact y.property
    exact (mem_range_reductionPullbackComparison_iff f g y a b (Prod.ext ha.symm hb.symm)).2
      (h a b (mem_nilradical.mp (Ideal.Quotient.eq.mp hc)))

end CommAlgCat
