/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.LebesgueUniversalCoveringConstant
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Constant-width completions in Lebesgue's covering problem

A set of diameter one lies in a maximal set of pairwise distances at most one. Such a set is the
intersection of its closed unit balls. At a support point in any unit direction, the point one unit
back in that direction lies in the intersection too. Thus a cover for all sets of constant width
one covers all convex sets of diameter one, with the same class of isometries.

## References

* S. Vrećica, [*A Note on Sets of Constant Width*](https://eudml.org/doc/258475), Publ. Inst.
  Math. (Beograd), N.S. 29 (43) (1981), Theorem 1, pp. 289–290. The theorem additionally controls
  the Jung ball of the completion; the covering reduction uses only containment and width.
-/

namespace MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted

@[expose] public noncomputable section

open Set Metric

/-- **Directional width.** For a planar set $K$ and a vector $u$ in the plane, the width of $K$
in direction $u$ is $\sup_{x \in K} \langle u, x \rangle - \inf_{x \in K} \langle u, x \rangle$,
where the supremum and infimum are taken in $\mathbb{R}$, with the convention that each is $0$
when the set of values $\langle u, x \rangle$ is empty or unbounded on that side.

It is only applied to nonempty compact $K$, where both extrema are attained. -/
def directionalWidth (K : Set Plane) (u : Plane) : ℝ :=
  sSup ((fun x : Plane => inner ℝ u x) '' K) -
    sInf ((fun x : Plane => inner ℝ u x) '' K)

/-- **Sets of constant width one.** A set $K$ in the Euclidean plane $\mathbb{R}^2$ has constant
width $1$ when it is nonempty, compact and convex and, for every unit vector $u$, its width in
direction $u$, namely $\sup_{x \in K} \langle u, x \rangle - \inf_{x \in K} \langle u, x \rangle$,
equals $1$. -/
def IsConstantWidthOne (K : Set Plane) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧
    ∀ u : Plane, ‖u‖ = 1 → directionalWidth K u = 1

/-- **Covering sets of constant width one suffices (statement).** The proposition that every
nonempty convex subset $\Omega$ of the Euclidean plane that contains a congruent copy of every
nonempty compact convex planar set of constant width $1$ is a universal convex cover, that is,
contains a congruent copy of every nonempty convex planar set of diameter $1$. -/
def vrecica1981ConstantWidthOneSuffices : Prop :=
  ∀ Ω : Set Plane,
    Ω.Nonempty →
      Convex ℝ Ω →
        (∀ K : Set Plane, IsConstantWidthOne K → CoversCongruentCopy Ω K) →
          IsUniversalConvexCover Ω

private def UnitBound (C : Set Plane) : Prop := ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ 1

private theorem exists_maximal_unitBound {K : Set Plane} (hK : UnitBound K) :
    ∃ C, K ⊆ C ∧ Maximal UnitBound C := by
  apply zorn_subset_nonempty {C | UnitBound C} _ K hK
  intro c hc hchain _
  refine ⟨⋃₀ c, ?_, fun s hs ↦ subset_sUnion_of_mem hs⟩
  rintro x ⟨s, hs, hx⟩ y ⟨t, ht, hy⟩
  rcases hchain.total hs ht with h | h
  · exact hc ht x (h hx) y hy
  · exact hc hs x hx y (h hy)

private theorem mem_maximal_iff {C : Set Plane} (hC : Maximal UnitBound C) (x : Plane) :
    x ∈ C ↔ ∀ y ∈ C, dist x y ≤ 1 := by
  refine ⟨fun hx ↦ hC.prop x hx, fun h ↦ hC.mem_of_prop_insert ?_⟩
  rintro a (rfl | ha) b (rfl | hb)
  · simp
  · exact h b hb
  · simpa [dist_comm] using h a ha
  · exact hC.prop a ha b hb

private theorem maximal_eq_iInter {C : Set Plane} (hC : Maximal UnitBound C) :
    C = ⋂ y ∈ C, closedBall y 1 := by
  ext x
  simpa only [mem_iInter, mem_closedBall] using mem_maximal_iff hC x

-- The deficit in the squared distance of a convex combination from a unit-ball center.
private theorem chord_sq (x z : Plane) (t : ℝ) :
    ‖(1 - t) • x + t • z‖ ^ 2 =
      (1 - t) * ‖x‖ ^ 2 + t * ‖z‖ ^ 2 - t * (1 - t) * ‖x - z‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm z x]
  ring

-- From two points in every unit ball, a short step from their chord stays in every ball.
private theorem chord_step_mem {C : Set Plane} (hC : Maximal UnitBound C) {a z : Plane}
    (ha : a ∈ C) (hz : z ∈ C) {u : Plane} (hu : ‖u‖ = 1) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1 - t) • a + t • z + (t * (1 - t) * ‖a - z‖ ^ 2 / 2) • u ∈ C := by
  apply (mem_maximal_iff hC _).mpr
  intro y hy
  let v := (1 - t) • (a - y) + t • (z - y)
  let s := t * (1 - t) * ‖a - z‖ ^ 2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hay : ‖a - y‖ ≤ 1 := by simpa only [dist_eq_norm] using hC.prop a ha y hy
  have hzy : ‖z - y‖ ≤ 1 := by simpa only [dist_eq_norm] using hC.prop z hz y hy
  have he : (a - y) - (z - y) = a - z := by abel
  have hv : ‖v‖ ^ 2 ≤ 1 - s := by
    rw [show ‖v‖ ^ 2 = _ from chord_sq (a - y) (z - y) t, he]
    have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hay 2)
      (sub_nonneg.mpr ht')
    have hz' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzy 2) ht
    dsimp [s]
    linarith
  have hv' : ‖v‖ ≤ 1 - s / 2 := by nlinarith [sq_nonneg (‖v‖ - 1)]
  have heq : (1 - t) • a + t • z + (s / 2) • u - y = v + (s / 2) • u := by
    dsimp [v]; module
  change dist ((1 - t) • a + t • z + (s / 2) • u) y ≤ 1
  rw [dist_eq_norm, heq]
  calc ‖v + (s / 2) • u‖ ≤ ‖v‖ + ‖(s / 2) • u‖ := norm_add_le _ _
    _ ≤ 1 := by rw [norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one]; linarith

-- Letting the chord parameter tend to zero gives the opposite end of a diametral chord.
private theorem antipode_mem {C : Set Plane} (hC : Maximal UnitBound C) {a u : Plane}
    (ha : a ∈ C) (hu : ‖u‖ = 1) (hmax : ∀ x ∈ C, inner ℝ u x ≤ inner ℝ u a) : a - u ∈ C := by
  apply (mem_maximal_iff hC _).mpr
  intro z hz
  have hstep (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
      (1 - t) * ‖a - z‖ ^ 2 / 2 ≤ inner ℝ u (a - z) := by
    have h := hmax _ (chord_step_mem hC ha hz hu ht.le ht')
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow,
      mul_one] at h
    rw [inner_sub_right]
    apply le_of_mul_le_mul_left (a := t)
    · linarith
    · exact ht
  have hlim : ‖a - z‖ ^ 2 / 2 ≤ inner ℝ u (a - z) := by
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) * ‖a - z‖ ^ 2 / 2) := by fun_prop
    have htend := hcont.continuousWithinAt (s := Ioi 0) (x := 0)
    have h := le_of_tendsto htend (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
      (fun t ht ↦ hstep t ht.1 ht.2.le))
    simpa using h
  rw [dist_eq_norm, show a - u - z = (a - z) - u by abel]
  have hs := norm_sub_sq_real (a - z) u
  rw [real_inner_comm u (a - z), hu] at hs
  nlinarith [sq_nonneg (‖a - z - u‖ - 1)]

private theorem maximal_constant_width {C : Set Plane} (hC : Maximal UnitBound C)
    (hne : C.Nonempty) : IsConstantWidthOne C := by
  have hclosed : IsClosed C := by
    rw [maximal_eq_iInter hC]
    exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closedBall
  obtain ⟨p, hp⟩ := hne
  have hcomp := (isCompact_closedBall p 1).of_isClosed_subset hclosed
    (fun x hx ↦ (mem_closedBall (x := p) (y := x)).mpr (hC.prop x hx p hp))
  refine ⟨⟨p, hp⟩, hcomp, ?_, ?_⟩
  · rw [maximal_eq_iInter hC]
    exact convex_iInter₂ fun y _ ↦ convex_closedBall y 1
  intro u hu
  obtain ⟨a, ha, hm⟩ := hcomp.exists_isMaxOn ⟨p, hp⟩
    (f := fun x ↦ inner ℝ u x) (continuous_const.inner continuous_id).continuousOn
  have hmax := isMaxOn_iff.mp hm
  have hb := antipode_mem hC ha hu hmax
  have hbval : inner ℝ u (a - u) = inner ℝ u a - 1 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hu, one_pow]
  have hgreat : IsGreatest ((fun x ↦ inner ℝ u x) '' C) (inner ℝ u a) :=
    ⟨mem_image_of_mem _ ha, forall_mem_image.mpr hmax⟩
  have hleast : IsLeast ((fun x ↦ inner ℝ u x) '' C) (inner ℝ u (a - u)) := by
    refine ⟨mem_image_of_mem _ hb, forall_mem_image.mpr (fun x hx ↦ ?_)⟩
    have hle := real_inner_le_norm u (a - x)
    rw [hu, one_mul, inner_sub_right, ← dist_eq_norm] at hle
    rw [hbval]
    linarith [hC.prop a ha x hx]
  rw [directionalWidth, hgreat.csSup_eq, hleast.csInf_eq, hbval]
  ring

private theorem exists_constant_width_superset {K : Set Plane} (hne : K.Nonempty)
    (hdiam : diam K = 1) : ∃ C, K ⊆ C ∧ IsConstantWidthOne C := by
  have hbounded : Bornology.IsBounded K := by
    by_contra hu
    exact zero_ne_one ((diam_eq_zero_of_unbounded hu).symm.trans hdiam)
  obtain ⟨C, hKC, hC⟩ := exists_maximal_unitBound (K := K) (fun _ hx _ hy ↦
    (dist_le_diam_of_mem hbounded hx hy).trans hdiam.le)
  exact ⟨C, hKC, maximal_constant_width hC (hne.mono hKC)⟩

/-- **Covering sets of constant width one suffices.** Let $\Omega$ be a nonempty convex subset of
the Euclidean plane that contains a congruent copy (an image under an isometry of the plane,
reflections allowed) of every nonempty compact convex planar set of constant width $1$. Then
$\Omega$ contains a congruent copy of every nonempty convex planar set of diameter $1$, that is,
$\Omega$ is a universal convex cover.

Source: Vrećica, A note on sets of constant width (1981). -/
theorem vrecica1981ConstantWidthOneSuffices_holds : vrecica1981ConstantWidthOneSuffices := by
  intro Ω hne hconv hcover
  refine ⟨hne, hconv, fun K hK ↦ ?_⟩
  obtain ⟨C, hKC, hC⟩ := exists_constant_width_superset hK.1 hK.2.2
  obtain ⟨e, he⟩ := hcover C hC
  exact ⟨e, (image_mono hKC).trans he⟩

end
end MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted
