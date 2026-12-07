/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSelection
public import Mathlib.Logic.Function.Coequalizer

/-!
# The equalizer of parallel higher-tuple selectors

If two restrictions agree, the original coordinates descend to the quotient identifying
each paired label. A word on the quotient can be read using a representative for each
position, so the descended coordinates still satisfy the original order bound.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

local notation "HasTuple[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] (k : ℕ) {n m p : ℕ}
  [HasProduct (fun _ : Fin n ↦ R)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)]
  [HasTuple[R,k,n]]
  [HasProduct (fun _ : Fin m ↦ R)] [HasProduct (fun _ : Fin (k + 1) → Fin m ↦ R)]
  [HasTuple[R,k,m]]
  [HasProduct (fun _ : Fin p ↦ R)] [HasProduct (fun _ : Fin (k + 1) → Fin p ↦ R)]
  [HasTuple[R,k,p]]

variable (u v : Fin m → Fin n) (e : Function.Coequalizer u v ≃ Fin p)

local notation "q" => (fun i ↦ e (Function.Coequalizer.mk u v i))

/-- The fork with apex the tuple locus on the numbered quotient and leg selecting
at the quotient image of each original label. -/
def selectorCoequalizerFork : Fork (select R k u) (select R k v) :=
  Fork.ofι (select R k q) (by
    rw [select_comp, select_comp]
    congr 1
    funext i
    exact congrArg e (Function.Coequalizer.condition u v i))

/-- The fork inclusion is the literal restriction along the quotient projection. -/
@[simp] theorem selectorCoequalizerFork_ι :
    (selectorCoequalizerFork R k u v e).ι = select R k q := rfl

/-- The numbered label quotient represents the actual equalizer of the two tuple
restrictions. The lift descends each coordinate, and tests each quotient word on
representatives of its positions. No separate equalizer of the selectors is assumed. -/
def selectorCoequalizerForkIsLimit : IsLimit (selectorCoequalizerFork R k u v e) := by
  refine Fork.IsLimit.mk' _ fun s ↦ ?_
  have paired : (fun i ↦ s.ι ≫ coord R k n i) ∘ u =
      (fun i ↦ s.ι ≫ coord R k n i) ∘ v := by
    funext i
    have h := congrArg (· ≫ coord R k m i) s.condition
    simpa only [Category.assoc, select_coord, Function.comp_apply] using h
  let a (j : Fin p) : s.pt ⟶ R :=
    Function.Coequalizer.desc u v (fun i ↦ s.ι ≫ coord R k n i) paired (e.symm j)
  have read (i : Fin n) : a (q i) = s.ι ≫ coord R k n i := by
    simp only [a, Equiv.symm_apply_apply, Function.Coequalizer.desc_mk]
  have onto : Function.Surjective (q : Fin n → Fin p) :=
    e.surjective.comp (Function.Coequalizer.mk_surjective u v)
  have words (w : Fin (k + 1) → Fin p) : ∏ i, a (w i) = 0 := by
    let rep (i : Fin (k + 1)) : Fin n := Classical.choose (onto (w i))
    have hr (i : Fin (k + 1)) : q (rep i) = w i := Classical.choose_spec (onto (w i))
    calc
      _ = ∏ i, s.ι ≫ coord R k n (rep i) :=
        Finset.prod_congr rfl fun i _ ↦ (congrArg a (hr i)).symm.trans (read (rep i))
      _ = _ := prod_coord R k n s.ι rep
  let descended := lift R k p a words
  refine ⟨descended, ?_, ?_⟩
  · change descended ≫ select R k q = s.ι
    apply hom_ext R k n
    intro i
    rw [Category.assoc, select_coord]
    exact (lift_coord R k p a words (q i)).trans (read i)
  · intro g hg
    let candidate : s.pt ⟶ higherInfinitesimalsTuple R k p := g
    have hc : candidate ≫ select R k q = s.ι := hg
    apply hom_ext R k p
    intro j
    obtain ⟨i, rfl⟩ := onto j
    have h := congrArg (· ≫ coord R k n i) hc
    rw [Category.assoc, select_coord] at h
    exact h.trans ((lift_coord R k p a words (q i)).trans (read i)).symm

end CategoryTheory.higherInfinitesimalsTuple
