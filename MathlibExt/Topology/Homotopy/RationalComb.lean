/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.PointedContractionNeighborhood
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Affine.AddTorsor
import MathlibExt.Topology.Homotopy.Contractible

/-!
# Deformation points of the triangular rational comb

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, Chapter 0, Exercises 5 and 6(a), printed p. 18.
-/

public noncomputable section

open Set Topology Function ContinuousMap Metric
open scoped unitInterval

namespace RationalComb

/-- **The triangular rational comb.**
Take the horizontal unit segment in the real plane and adjoin, at every rational abscissa
$r$ in $[0,1]$, the vertical segment from height zero to height $1-r$.
The comb has the subspace topology of the plane.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercise 6(a), p. 18, for this space. -/
abbrev Space := {z : ℝ × ℝ // 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1 ∧
  (z.2 = 0 ∨ z.1 ∈ range ((↑) : ℚ → ℝ))}

abbrev x (z : Space) := z.val.1
abbrev y (z : Space) := z.val.2
abbrev base : Set Space := {z | y z = 0}
abbrev upper : Set Space := {z | 0 < y z}
lemma isOpen_upper : IsOpen upper := isOpen_lt continuous_const
  (continuous_snd.comp continuous_subtype_val)

abbrev foot (a : I) : Space :=
  ⟨(a.val, 0), a.property.1, le_rfl, by simpa using a.property.2, Or.inl rfl⟩
private lemma x_le_one (z : Space) : x z ≤ 1 := by linarith [z.property.2.1, z.property.2.2.1]

private def down (t : I) (z : Space) : Space := ⟨(x z, (1 - t.val) * y z), z.property.1, by
  have ht := t.property; have hy := z.property.2.1; have hs := z.property.2.2.1
  refine ⟨mul_nonneg (sub_nonneg.mpr ht.2) hy, ?_, ?_⟩
  · nlinarith [mul_nonneg ht.1 hy]
  · rcases z.property.2.2.2 with he | hr
    · left; change (1 - t.val) * z.val.2 = 0; rw [he, mul_zero]
    · exact Or.inr hr⟩

-- Vertical projection to the base segment, regarded as a self-map.
def floorMap : C(Space, Space) := ⟨fun z => foot ⟨x z, z.property.1, x_le_one z⟩, by
  apply Continuous.subtype_mk
  exact (continuous_fst.comp continuous_subtype_val).prodMk continuous_const⟩

/-- **Vertical deformation of the rational comb onto its base.**
Multiply each height by $1-t$ for $0\le t\le1$ and keep its abscissa unchanged. This
deforms the identity to the vertical projection, fixing every point of the base throughout.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercise 6(a), p. 18, for the comb and the deformation
question. The displayed common deformation onto its whole base is derived here. -/
def lower : (ContinuousMap.id Space).HomotopyRel floorMap base where
  toFun q := down q.1 q.2
  continuous_toFun := by unfold down; fun_prop
  map_zero_left z := by apply Subtype.ext; simp [down]
  map_one_left z := by apply Subtype.ext; simp [down, floorMap]
  prop' t z hz := by
    apply Subtype.ext; change (_, (1 - t.val) * y z) = (x z, y z)
    rw [show y z = 0 from hz, mul_zero]

lemma lower_apply (t : I) (z : Space) : (lower (t, z)).val = (x z, (1 - t.val) * y z) := by rfl

private def abscissa (z : Space) : I := ⟨x z, z.property.1, x_le_one z⟩

private def glide (p : Space) (t : I) (z : Space) : Space :=
  foot (Set.Icc.convexComb (abscissa z) (abscissa p) t)

private def along (p : Space) (hp : p ∈ base) :
    floorMap.HomotopyRel (ContinuousMap.const Space p) {p} where
  toFun q := glide p q.1 q.2
  continuous_toFun := by
    unfold glide; apply Continuous.subtype_mk; simp only [Icc.coe_convexComb, abscissa]; fun_prop
  map_zero_left z := by apply Subtype.ext; simp [glide, abscissa, floorMap]
  map_one_left z := by
    apply Subtype.ext; change (_, (0 : ℝ)) = (x p, y p); simp [show y p = 0 from hp, abscissa]
  prop' t z hz := by
    obtain rfl : z = p := hz; apply Subtype.ext
    change ((1 - t.val) * x z + t.val * x z, 0) = (x z, 0); congr 1; ring

/-- **A contraction fixing any prescribed base point of the rational comb.**
For every point of the full horizontal segment, including irrational abscissas, the comb
contracts to that point while leaving it fixed at every time.

Source: This deformation is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
Chapter 0, Exercise 6(a), p. 18. -/
def contraction (p : Space) (hp : p ∈ base) :
    (ContinuousMap.id Space).HomotopyRel (ContinuousMap.const Space p) {p} := by
  have h : (ContinuousMap.id Space).HomotopyRel floorMap {p} :=
    ⟨lower.toHomotopy, fun t z hz => lower.eq_fst t (show z ∈ base from hz ▸ hp)⟩
  exact h.trans (along p hp)

/-- **The two stages of the rational comb contraction.**
For a target on the base and a starting point $(a,b)$, the first half of the contraction
runs down the starting tooth from $(a,b)$ to $(a,0)$. In the second half it runs along
the base from $(a,0)$ to the target. Both stages are linear in time.

Source: A contraction to each base point is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
Chapter 0, Exercise 6(a), p. 18. The two-stage parametrization is chosen here. -/
lemma contraction_apply (p : Space) (hp : p ∈ base) (t : I) (z : Space) :
    (contraction p hp (t, z)).val = if (t : ℝ) ≤ 1 / 2 then (x z, (1 - 2 * t.val) * y z)
      else ((1 - (2 * t.val - 1)) * x z + (2 * t.val - 1) * x p, 0) := by
  unfold contraction; rw [HomotopyRel.trans_apply]; split_ifs <;> rfl

private lemma dist_down_le (p : Space) (hp : p ∈ base) (t : I) (z : Space) :
    dist (down t z) p ≤ dist z p := by
  change max |x z - x p| |(1 - t.val) * y z - y p| ≤ max |x z - x p| |y z - y p|
  rw [show y p = 0 from hp, sub_zero, sub_zero, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr t.property.2)]
  exact max_le_max_left _ (mul_le_of_le_one_left (abs_nonneg _) (by linarith [t.property.1]))

private lemma dist_glide_le (p : Space) (hp : p ∈ base) (t : I) (z : Space) :
    dist (glide p t z) p ≤ dist z p := by
  have he : x (glide p t z) = AffineMap.lineMap (x z) (x p) (t : ℝ) :=
    (AffineMap.lineMap_apply_ring ..).symm
  change max (dist (x (glide p t z)) (x p)) (dist 0 (y p)) ≤ max (dist (x z) (x p)) _
  rw [he, dist_lineMap_right, show y p = 0 from hp, dist_self, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr t.property.2)]
  exact max_le_max (mul_le_of_le_one_left dist_nonneg (by linarith [t.property.1])) dist_nonneg

lemma contraction_dist_le (p : Space) (hp : p ∈ base) (t : I) (z : Space) :
    dist (contraction p hp (t, z)) p ≤ dist z p := by
  unfold contraction; rw [HomotopyRel.trans_apply]; split_ifs
  · exact dist_down_le p hp _ z
  · exact dist_glide_le p hp _ z

/-- **Balls centered on the comb's base contract within themselves.**
In the maximum metric inherited from the plane, any open ball of positive radius about a
base point of the rational comb contracts to its center, with that center fixed throughout.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercises 5 and 6(a), p. 18, pose the neighborhood
inclusion and comb contraction problems. Invariance of these particular balls is derived here. -/
def ballContraction (p : Space) (hp : p ∈ base) (r : ℝ) (hr : 0 < r) :
    let b := (⟨p, mem_ball_self hr⟩ : ball p r)
    (ContinuousMap.id (ball p r)).HomotopyRel (ContinuousMap.const _ b) {b} := by
  intro b; let H := contraction p hp
  refine ⟨{ toFun := fun q => ⟨H (q.1, q.2.val),
              lt_of_le_of_lt (contraction_dist_le p hp q.1 q.2.val) q.2.property⟩
            continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
              (continuous_subtype_val.comp continuous_snd))).subtype_mk _
            map_zero_left := fun z => Subtype.ext (H.apply_zero z.val)
            map_one_left := fun z => Subtype.ext (H.apply_one z.val) }, ?_⟩
  intro t z hz; obtain rfl := hz; exact Subtype.ext (H.eq_fst t (mem_singleton p))

lemma ballContraction_apply (p : Space) (hp : p ∈ base) (r : ℝ) (hr : 0 < r)
    (t : I) (z : ball p r) :
    (ballContraction p hp r hr (t, z)).val = contraction p hp (t, z.val) := by rfl

/-- **The triangular rational comb is contractible.**
The entire comb is homotopy equivalent to a point, without any condition on a base point.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercise 6(a), p. 18, asks for a deformation retraction
to each point on the base. Ordinary contractibility follows. -/
lemma contractible : ContractibleSpace Space :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨foot 0, ⟨(contraction (foot 0) rfl).toHomotopy⟩⟩

-- A connected set above the base projects to a connected subset of the rational line.
private lemma abscissa_constant {C : Set Space} (hC : IsPreconnected C) (h : C ⊆ upper)
    {a b : Space} (ha : a ∈ C) (hb : b ∈ C) : x a = x b := by
  have ht := Rat.isUniformEmbedding_coe_real.isEmbedding.isTotallyDisconnected_range.mpr
    (inferInstance : TotallyDisconnectedSpace ℚ)
  refine ht (x '' C) ?_ (hC.image _ (continuous_fst.comp continuous_subtype_val).continuousOn)
    (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  rintro _ ⟨z, hz, rfl⟩; exact z.property.2.2.2.resolve_left (h hz).ne'

/-- **Paths above the base of the rational comb stay on one tooth.**
Two comb points at strictly positive height can be joined without reaching height zero
exactly when their abscissas are equal. This includes the endpoints at the tops of teeth.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercise 6(a), p. 18, poses the comb deformation problem.
The path-component description is derived here. -/
theorem joinedIn_upper_iff (a b : Space) (ha : a ∈ upper) (hb : b ∈ upper) :
    JoinedIn upper a b ↔ x a = x b := by
  constructor
  · rintro ⟨γ, hγ⟩; exact abscissa_constant (isPreconnected_range γ.continuous)
      (range_subset_iff.mpr hγ) γ.source_mem_range γ.target_mem_range
  · intro h
    let ht := Path.segment (y a) (y b)
    have inTooth (t : I) : ht t ∈ Ioc 0 (1 - x a) := by
      have bound (p : Space) : y p ≤ 1 - x p := by linarith [p.property.2.2.1]
      exact (convex_Ioc (0 : ℝ) (1 - x a)).lineMap_mem ⟨ha, bound a⟩ ⟨hb, h ▸ bound b⟩ t.property
    let γ : Path a b := {
      toFun := fun t => ⟨(x a, ht t), a.property.1, (inTooth t).1.le,
        by linarith [(inTooth t).2], Or.inr (a.property.2.2.2.resolve_left ha.ne')⟩
      continuous_toFun := (continuous_const.prodMk ht.continuous).subtype_mk _
      source' := Subtype.ext (Prod.ext rfl ht.source)
      target' := Subtype.ext (Prod.ext h ht.target) }
    exact ⟨γ, fun t => (inTooth t).1⟩

/-- **Connected components above the base are the positive teeth.**
In the open part of the rational comb at positive height, the connected component of each
point consists exactly of the positive points with the same abscissa.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercise 6(a), p. 18, for the comb. The connected
component calculation in its upper open subspace is derived here. -/
theorem connectedComponentIn_upper (p : Space) (hp : p ∈ upper) :
    connectedComponentIn upper p = {q | q ∈ upper ∧ x q = x p} := by
  ext q; constructor
  · intro hq; refine ⟨connectedComponentIn_subset _ _ hq, ?_⟩
    exact abscissa_constant isPreconnected_connectedComponentIn (connectedComponentIn_subset ..)
      hq (mem_connectedComponentIn hp)
  · rintro ⟨hq, he⟩; obtain ⟨γ, hγ⟩ := (joinedIn_upper_iff p q hp hq).mpr he.symm
    exact (isPreconnected_range γ.continuous).subset_connectedComponentIn γ.source_mem_range
      (range_subset_iff.mpr hγ) γ.target_mem_range

private lemma nearby_other_tooth {p : Space} (hp : p ∈ upper) {V : Set Space} (hV : V ∈ 𝓝 p) :
    ∃ q ∈ V, q ∈ upper ∧ x q ≠ x p := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨r, hr₀, hr₁⟩ := exists_rat_btwn (show x p < x p + min ε (y p) by
    exact lt_add_of_pos_right _ (lt_min hε hp))
  have step : (r : ℝ) - x p < min ε (y p) := by linarith
  have he := (lt_min_iff.mp step).1
  have hy := (lt_min_iff.mp step).2
  let q : Space := ⟨(r, y p - (r - x p)), le_trans p.property.1 hr₀.le, (sub_pos.mpr hy).le,
    by change (r : ℝ) + (y p - (r - x p)) ≤ 1; linarith [p.property.2.2.1], Or.inr ⟨r, rfl⟩⟩
  refine ⟨q, hball ?_, sub_pos.mpr hy, ne_of_gt hr₀⟩
  change max |(r : ℝ) - x p| |(y p - (r - x p)) - y p| < ε
  rw [show y p - ((r : ℝ) - x p) - y p = -((r : ℝ) - x p) by ring, abs_neg, max_self,
    abs_of_pos (sub_pos.mpr hr₀)]; exact he

/-- **No smaller neighborhood contracts inside the upper comb.**
At any point of positive height, the part of the comb above the base is an open neighborhood
in which no inclusion of a smaller neighborhood of that point is nullhomotopic.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercises 5 and 6(a), p. 18, pose the neighborhood
criterion and comb deformation problems. The obstructing open set at each positive height
is derived here. -/
theorem upper_not_nullhomotopic {p : Space} (hp : p ∈ upper) {V : Set Space} (hV : V ∈ 𝓝 p)
    (h : V ⊆ upper) : ¬ (ContinuousMap.inclusion h).Nullhomotopic := by
  intro hn
  obtain ⟨q, hq, hqU, hne⟩ := nearby_other_tooth hp hV
  have joined := ContinuousMap.Nullhomotopic.joined_apply _ hn (⟨q, hq⟩ : V) ⟨p, mem_of_mem_nhds hV⟩
  exact hne ((joinedIn_upper_iff q p hqU hp).mp ((joinedIn_iff_joined hqU hp).mpr joined))

/-- **The local contractibility locus of the rational comb.**
At a point of the rational comb, every neighborhood contains a smaller neighborhood whose
inclusion into the first is nullhomotopic if and only if the point has height zero. Here a
nullhomotopy of the inclusion is not required to fix the chosen point.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercises 5 and 6(a), p. 18, pose the neighborhood
criterion and comb deformation problems. The pointwise biconditional is derived here. -/
theorem locally_contractible_at_iff (p : Space) :
    (∀ U ∈ 𝓝 p, ∃ (V : Set Space) (h : V ⊆ U),
      V ∈ 𝓝 p ∧ (ContinuousMap.inclusion h).Nullhomotopic) ↔ p ∈ base := by
  constructor
  · intro h; by_contra hp
    have pos : p ∈ upper := lt_of_le_of_ne p.property.2.1 (Ne.symm hp)
    obtain ⟨V, sub, hV, hn⟩ := h upper (isOpen_upper.mem_nhds pos)
    exact upper_not_nullhomotopic pos hV sub hn
  · exact fun hp => (contraction p hp).exists_nullhomotopic_neighborhood_inclusion

/-- **The deformation points of the rational comb are precisely its base.**
The identity map of the comb contracts to a specified point while fixing that point
throughout if and only if the point is on the horizontal base segment.

Source: This characterization is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
Chapter 0, Exercise 6(a), p. 18, with the neighborhood criterion posed in Exercise 5. -/
theorem pointed_contraction_iff (p : Space) :
    (ContinuousMap.id Space).HomotopicRel (ContinuousMap.const Space p) {p} ↔ p ∈ base := by
  exact ⟨fun ⟨H⟩ =>
    (locally_contractible_at_iff p).mp H.exists_nullhomotopic_neighborhood_inclusion,
    fun hp => ⟨contraction p hp⟩⟩

/-- **No connected neighborhood above the base of the rational comb.**
At every positive-height point, no neighborhood contained in the upper comb is connected.
This includes the top of the tooth at abscissa zero.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercise 6(a), p. 18, for the comb. The failure of
connected neighborhoods in this open set is derived here. -/
theorem upper_not_preconnected {p : Space} (hp : p ∈ upper) {V : Set Space}
    (hV : V ∈ 𝓝 p) (sub : V ⊆ upper) : ¬ IsPreconnected V := by
  obtain ⟨q, hq, _, hne⟩ := nearby_other_tooth hp hV
  exact fun hc => hne (abscissa_constant hc sub hq (mem_of_mem_nhds hV))

end RationalComb
