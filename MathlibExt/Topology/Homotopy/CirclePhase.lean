/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Relative homotopies of circle maps and real phases

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §1.1, pp. 29–31 (the circle covering), and §1.3,
  Proposition 1.30, p. 60; Exercise 9, p. 79. Page numbers are printed pages.
-/

public noncomputable section

open Function Set Topology ContinuousMap
open scoped unitInterval

namespace AddCircle.Phase

variable {X : Type*} [TopologicalSpace X] {p : ℝ}

private abbrev proj : C(ℝ, AddCircle p) := ⟨(↑), QuotientAddGroup.continuous_mk⟩
private abbrev cov (p : ℝ) := AddCircle.isCoveringMap_coe p

/-- **A relative homotopy of circle maps is a real phase vanishing on the marked set.**
For a space $X$, a subset $A$, and continuous maps $f,g:X\to\mathbb R/p\mathbb Z$,
a homotopy from $f$ to $g$ fixed on $A$ exists if and only if
$g-f$ lifts to a continuous real function that is zero on $A$. Neither $X$ nor $A$ need be
connected. At $p=0$ the target is the quotient by the zero subgroup.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, pp. 29–31, for the circle covering, and §1.3,
Proposition 1.30, p. 60, for homotopy lifting. The relative difference criterion is derived here. -/
theorem homotopicRel_iff (f g : C(X, AddCircle p)) (A : Set X) :
    f.HomotopicRel g A ↔ ∃ L : C(X, ℝ), (∀ x, (L x : AddCircle p) = g x - f x) ∧
      ∀ x ∈ A, L x = 0 := by
  constructor
  · rintro ⟨H⟩
    let D : C(I × X, AddCircle p) := H.toHomotopy.toContinuousMap - f.comp ContinuousMap.snd
    have h₀ (x : X) : D (0, x) = ((0 : ℝ) : AddCircle p) := by
      change H (0, x) - f x = _; rw [H.apply_zero, sub_self]; rfl
    let K := (cov p).liftHomotopy D (ContinuousMap.const X (0 : ℝ)) h₀
    have lifts (t : I) (x : X) : ((K (t, x) : ℝ) : AddCircle p) = D (t, x) :=
      congrFun ((cov p).liftHomotopy_lifts D _ h₀) (t, x)
    refine ⟨K.curry 1, fun x => (lifts 1 x).trans ?_, ?_⟩
    · change H (1, x) - f x = _; rw [H.apply_one]
    · intro a ha
      have he (t : I) : ((K (t, a) : ℝ) : AddCircle p) = 0 := by
        rw [lifts]; change H (t, a) - f a = 0; rw [H.eq_fst t ha, sub_self]
      exact ((cov p).const_of_comp (K.continuous.comp (continuous_id.prodMk continuous_const))
        (fun t u => (he t).trans (he u).symm) 1 0).trans ((cov p).liftHomotopy_zero D _ h₀ a)
  · rintro ⟨L, hL, hA⟩
    let H : C(I × X, AddCircle p) := f.comp ContinuousMap.snd + proj.comp
      ⟨fun q => q.1.val * L q.2, (continuous_subtype_val.comp continuous_fst).mul
        (L.continuous.comp continuous_snd)⟩
    refine ⟨⟨H, ?_, ?_⟩, ?_⟩
    · intro x; change f x + (((0 : I).val * L x : ℝ) : AddCircle p) = f x; simp
    · intro x; change f x + (((1 : ℝ) * L x : ℝ) : AddCircle p) = g x
      rw [one_mul, hL]; abel
    · intro t a ha; change f a + (((t : ℝ) * L a : ℝ) : AddCircle p) = f a; simp [hA a ha]

/-- **Two circle maps are homotopic exactly when their difference has a continuous lift.**
For any space $X$ and real number $p$, maps $f,g:X\to\mathbb R/p\mathbb Z$ are homotopic
if and only if the difference $g-f$ is represented by a continuous real function.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Proposition 1.30, p. 60, for homotopy lifting, and Exercise 9,
p. 79, which poses nullhomotopy under a finite fundamental group hypothesis. The arbitrary
source and two-map criterion are derived here. -/
theorem homotopic_iff (f g : C(X, AddCircle p)) :
    f.Homotopic g ↔ ∃ L : C(X, ℝ), ∀ x, (L x : AddCircle p) = g x - f x := by
  simpa using homotopicRel_iff f g ∅

/-- **A relative circle homotopy tests equality of the real phase on the marked set.**
Let $X$ be preconnected and $p$ a real number. Suppose $f,g:X\to\mathbb R/p\mathbb Z$
agree on $A$ and $g-f$ has a specified continuous real lift $L$. Then $f$ and $g$ are homotopic
relative to $A$ exactly when $L$ takes the same value at all points of $A$. Equality only modulo
the period is not sufficient.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Proposition 1.34, p. 62, for uniqueness of lifts on a
connected source from one specified value. This marked-set criterion is derived here. -/
theorem homotopicRel_iff_phase_constant [PreconnectedSpace X] (f g : C(X, AddCircle p))
    (A : Set X) (he : EqOn f g A) (L : C(X, ℝ)) (hL : ∀ x, (L x : AddCircle p) = g x - f x) :
    f.HomotopicRel g A ↔ ∀ x ∈ A, ∀ y ∈ A, L x = L y := by
  constructor
  · intro H; obtain ⟨M, hM, hA⟩ := (homotopicRel_iff f g A).mp H
    intro x hx y hy
    have diff (z : X) : ((L z - M z : ℝ) : AddCircle p) = 0 := by
      rw [AddCircle.coe_sub, hL, hM, sub_self]
    have e := (cov p).const_of_comp (L.continuous.sub M.continuous)
      (fun z w => (diff z).trans (diff w).symm) x y
    change L x - M x = L y - M y at e
    simpa only [hA x hx, hA y hy, sub_zero] using e
  · intro h; classical
    by_cases ha : A.Nonempty
    · obtain ⟨a, ha⟩ := ha
      refine (homotopicRel_iff ..).mpr ⟨L - ContinuousMap.const X (L a), ?_, ?_⟩
      · intro x; change ((L x - L a : ℝ) : AddCircle p) = _
        rw [AddCircle.coe_sub, hL, hL, he ha, sub_self, sub_zero]
      · intro x hx; exact sub_eq_zero.mpr (h x hx a ha)
    · exact (homotopicRel_iff ..).mpr ⟨L, hL, fun x hx => (ha ⟨x, hx⟩).elim⟩

/-- **A nullhomotopic circle map is exactly one with a global real phase.**
For a continuous map from any space to $\mathbb R/p\mathbb Z$, nullhomotopy is equivalent
to the existence of a continuous real lift. No connectivity hypothesis on the source is needed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Proposition 1.30, p. 60, for homotopy lifting, and
Exercise 9, p. 79, which asks for nullhomotopy when the fundamental group is finite.
The characterization by a global real lift is derived here. -/
theorem nullhomotopic_iff_lift (f : C(X, AddCircle p)) :
    f.Nullhomotopic ↔ ∃ L : C(X, ℝ), ∀ x, (L x : AddCircle p) = f x := by
  constructor
  · rintro ⟨z, h⟩
    obtain ⟨L, hL⟩ := (homotopic_iff _ _).mp h.symm
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples p) z
    refine ⟨L + ContinuousMap.const X b, fun x => ?_⟩
    change ((L x + b : ℝ) : AddCircle p) = _
    rw [AddCircle.coe_add, hL, hb, ContinuousMap.const_apply, sub_add_cancel]
  · rintro ⟨L, hL⟩; refine ⟨0, Homotopic.symm ((homotopic_iff _ _).mpr ⟨L, fun x => ?_⟩)⟩
    simpa using hL x

end AddCircle.Phase
