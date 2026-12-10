/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boundary promotion for minimum enclosing disks

A restricted disk encloses the input and passes through every prescribed boundary point.
Its minimum need not exist for arbitrary restrictions. We work with the minimizer relation,
so in particular no default center is assigned to the empty input. The insertion step is
proved by interpolating disks in squared-distance coordinates.

## References

* David M. Mount, [*CMSC 754: Computational Geometry*][mount2020], University of Maryland,
  Spring 2020, Lecture 21, pp. 138–139: the insertion claim and the one- and two-point
  boundary restrictions. The compactness and uniqueness arguments below do not require
  general position.

[mount2020]: https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf
-/

public section

namespace Cslib.Algorithms.Lean.Geometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A closed disk in the Euclidean plane, represented by its center and nonnegative radius. -/
@[ext] structure EnclosingDisk where
  center : Plane
  radius : ℝ
  radius_nonneg : 0 ≤ radius

/-- The disk encloses `Q` and has every point of `R` on its boundary (hence also inside). -/
@[expose] def EnclosingDisk.Feasible (d : EnclosingDisk) (Q R : Finset Plane) : Prop :=
  (∀ x ∈ Q, dist x d.center ≤ d.radius) ∧ ∀ x ∈ R, dist x d.center = d.radius

/-- A feasible disk whose radius is least among all feasible disks for these inputs. -/
@[expose] def EnclosingDisk.IsMinimum (d : EnclosingDisk) (Q R : Finset Plane) : Prop :=
  d.Feasible Q R ∧ ∀ e : EnclosingDisk, e.Feasible Q R → d.radius ≤ e.radius

private theorem covers {Q R : Finset Plane} {d : EnclosingDisk} (h : d.Feasible Q R)
    {x : Plane} (hx : x ∈ Q ∪ R) : dist x d.center ≤ d.radius := by
  rcases Finset.mem_union.mp hx with hQ | hR
  · exact h.1 x hQ
  · exact (h.2 x hR).le

private theorem closed_constraints (Q R : Finset Plane) : IsClosed
    {v : Plane × ℝ | (∀ x ∈ Q, dist x v.1 ≤ v.2) ∧ ∀ x ∈ R, dist x v.1 = v.2} := by
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (continuous_const.dist continuous_fst) continuous_snd).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_const.dist continuous_fst) continuous_snd)

private theorem attain {Q R : Finset Plane} (hne : (Q ∪ R).Nonempty)
    {w : EnclosingDisk} (hw : w.Feasible Q R) : ∃ d : EnclosingDisk, d.IsMinimum Q R := by
  obtain ⟨a, ha⟩ := hne
  let K := (Metric.closedBall a w.radius ×ˢ Set.Icc 0 w.radius) ∩
    {v : Plane × ℝ | (∀ x ∈ Q, dist x v.1 ≤ v.2) ∧ ∀ x ∈ R, dist x v.1 = v.2}
  have memK (d : EnclosingDisk) (hd : d.Feasible Q R) (hr : d.radius ≤ w.radius) :
      (d.center, d.radius) ∈ K := by
    exact ⟨⟨by simpa [Metric.mem_closedBall, dist_comm] using (covers hd ha).trans hr,
      d.radius_nonneg, hr⟩, hd⟩
  have hc : IsCompact K :=
    ((isCompact_closedBall a _).prod isCompact_Icc).inter_right (closed_constraints Q R)
  obtain ⟨v, hv, hmin⟩ := hc.exists_isMinOn ⟨_, memK w hw le_rfl⟩ continuous_snd.continuousOn
  refine ⟨⟨v.1, v.2, hv.1.2.1⟩, hv.2, ?_⟩
  intro e he
  by_cases h : e.radius ≤ w.radius
  · exact (isMinOn_iff.mp hmin) _ (memK e he h)
  · exact hv.1.2.2.trans (le_of_not_ge h)

-- A disk's signed squared slack is positive inside and zero on its boundary.
private noncomputable def slack (d : EnclosingDisk) (x : Plane) :=
  d.radius ^ 2 - dist x d.center ^ 2

private theorem slack_nonneg_iff (d : EnclosingDisk) (x : Plane) :
    0 ≤ slack d x ↔ dist x d.center ≤ d.radius :=
  sub_nonneg.trans (sq_le_sq₀ dist_nonneg d.radius_nonneg)

private theorem slack_zero_iff (d : EnclosingDisk) (x : Plane) :
    slack d x = 0 ↔ dist x d.center = d.radius := by
  rw [slack, sub_eq_zero, sq_eq_sq₀ d.radius_nonneg dist_nonneg, eq_comm]

private noncomputable def blendCenter (a b : EnclosingDisk) (t : ℝ) : Plane :=
  (1 - t) • a.center + t • b.center

private noncomputable def blendSq (a b : EnclosingDisk) (t : ℝ) : ℝ :=
  (1 - t) * a.radius ^ 2 + t * b.radius ^ 2 - t * (1 - t) * dist a.center b.center ^ 2

private theorem blend_identity (a b : EnclosingDisk) (t : ℝ) (x : Plane) :
    blendSq a b t - dist x (blendCenter a b t) ^ 2 =
      (1 - t) * slack a x + t * slack b x := by
  simp only [blendSq, blendCenter, slack, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
    Real.dist_eq, sq_abs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem blend_feasible {a b : EnclosingDisk} {Q R : Finset Plane}
    (ha : a.Feasible Q R) (hb : b.Feasible Q R) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : 0 ≤ blendSq a b t) :
    (⟨blendCenter a b t, √(blendSq a b t), Real.sqrt_nonneg _⟩ : EnclosingDisk).Feasible Q R := by
  let d : EnclosingDisk := ⟨blendCenter a b t, √(blendSq a b t), Real.sqrt_nonneg _⟩
  have hs (x : Plane) : slack d x = (1 - t) * slack a x + t * slack b x := by
    change √(blendSq a b t) ^ 2 - dist x (blendCenter a b t) ^ 2 = _
    rw [Real.sq_sqrt h, blend_identity]
  constructor
  · intro x hx
    apply (slack_nonneg_iff d x).mp
    rw [hs]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') ((slack_nonneg_iff a x).mpr (ha.1 x hx)))
      (mul_nonneg ht ((slack_nonneg_iff b x).mpr (hb.1 x hx)))
  · intro x hx
    apply (slack_zero_iff d x).mp
    rw [hs, (slack_zero_iff a x).mpr (ha.2 x hx), (slack_zero_iff b x).mpr (hb.2 x hx)]
    ring

private theorem unique_minimum {Q R : Finset Plane} (hne : (Q ∪ R).Nonempty)
    {a b : EnclosingDisk} (ha : a.IsMinimum Q R) (hb : b.IsMinimum Q R) : a = b := by
  have hr := (ha.2 b hb.1).antisymm (hb.2 a ha.1)
  refine EnclosingDisk.ext ?_ hr
  by_contra hcenters
  obtain ⟨x, hx⟩ := hne
  have h₁ := (slack_nonneg_iff a x).mpr (covers ha.1 hx)
  have h₂ := (slack_nonneg_iff b x).mpr (covers hb.1 hx)
  have h : 0 ≤ blendSq a b (1 / 2) := by
    linarith [blend_identity a b (1 / 2) x, sq_nonneg (dist x (blendCenter a b (1 / 2)))]
  have hf := blend_feasible ha.1 hb.1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) h
  have hmin := ha.2 _ hf
  change a.radius ≤ √(blendSq a b (1 / 2)) at hmin
  have hs := (sq_le_sq₀ a.radius_nonneg (Real.sqrt_nonneg _)).mpr hmin
  rw [Real.sq_sqrt h, blendSq, ← hr] at hs
  nlinarith [sq_pos_of_pos (dist_pos.mpr hcenters)]

private theorem empty_minimum (d : EnclosingDisk) : d.IsMinimum ∅ ∅ ↔ d.radius = 0 := by
  have hempty (e : EnclosingDisk) : e.Feasible ∅ ∅ := by simp [EnclosingDisk.Feasible]
  constructor
  · intro h
    exact (h.2 ⟨d.center, 0, le_rfl⟩ (hempty _)).antisymm d.radius_nonneg
  · intro h
    exact ⟨hempty d, fun e _ => h ▸ e.radius_nonneg⟩

private theorem forget_insert {d : EnclosingDisk} {p : Plane} {Q R : Finset Plane}
    (hd : d.Feasible (insert p Q) R) : d.Feasible Q R :=
  ⟨fun x hx => hd.1 x (Finset.mem_insert_of_mem hx), hd.2⟩

private theorem outside_radius_lt {Q R : Finset Plane} (hne : (Q ∪ R).Nonempty) {p : Plane}
    {a b : EnclosingDisk} (ha : a.IsMinimum (insert p Q) R) (hb : b.IsMinimum Q R)
    (hout : b.radius < dist p b.center) : b.radius < a.radius := by
  have hf := forget_insert ha.1
  refine (hb.2 a hf).lt_of_ne fun he => ?_
  have hold : a.IsMinimum Q R := ⟨hf, fun e h => he ▸ hb.2 e h⟩
  have hab := unique_minimum hne hold hb
  exact hout.not_ge (hab ▸ ha.1.1 p (Finset.mem_insert_self p Q))

-- The signed slack of the inserted point crosses zero strictly between the two disks.
private theorem contact_parameter {A B : ℝ} (hA : 0 < A) (hB : B < 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - t) * A + t * B = 0 := by
  have hd : 0 < A - B := by linarith
  refine ⟨A / (A - B), div_pos hA hd, (div_lt_one hd).mpr (by linarith), ?_⟩
  have h := (div_mul_cancel₀ A hd.ne')
  linarith only [show A / (A - B) * A - A / (A - B) * B = A by simpa [mul_sub] using h]

private theorem boundary_of_outside {Q R : Finset Plane} (hne : (Q ∪ R).Nonempty) {p : Plane}
    {a b : EnclosingDisk} (ha : a.IsMinimum (insert p Q) R) (hb : b.IsMinimum Q R)
    (hout : b.radius < dist p b.center) : dist p a.center = a.radius := by
  have hr := outside_radius_lt hne ha hb hout
  refine (ha.1.1 p (Finset.mem_insert_self p Q)).eq_of_not_lt fun hin => ?_
  have hA : 0 < slack a p := sub_pos.mpr ((sq_lt_sq₀ dist_nonneg a.radius_nonneg).mpr hin)
  have hB : slack b p < 0 := sub_neg.mpr ((sq_lt_sq₀ b.radius_nonneg dist_nonneg).mpr hout)
  obtain ⟨t, ht, ht', hz⟩ := contact_parameter hA hB
  have hs := sub_eq_zero.mp ((blend_identity a b t p).trans hz)
  have h := hs.ge.trans' (sq_nonneg _)
  let d : EnclosingDisk := ⟨blendCenter a b t, √(blendSq a b t), Real.sqrt_nonneg _⟩
  have hd : d.Feasible Q R := blend_feasible (forget_insert ha.1) hb.1 ht.le ht'.le h
  have hp : dist p d.center = d.radius := by
    change dist p (blendCenter a b t) = √(blendSq a b t)
    rw [hs, Real.sqrt_sq dist_nonneg]
  have hf : d.Feasible (insert p Q) R :=
    ⟨fun x hx => (Finset.mem_insert.mp hx).elim (fun e => e ▸ hp.le) (hd.1 x), hd.2⟩
  have hl := (sq_le_sq₀ a.radius_nonneg d.radius_nonneg).mpr (ha.2 d hf)
  change a.radius ^ 2 ≤ √(blendSq a b t) ^ 2 at hl
  rw [Real.sq_sqrt h, blendSq] at hl
  have hlt := mul_lt_mul_of_pos_left ((sq_lt_sq₀ b.radius_nonneg a.radius_nonneg).mpr hr) ht
  linarith [mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr ht'.le))
    (sq_nonneg (dist a.center b.center))]

private theorem promoted_minimum {Q R : Finset Plane} {p : Plane} {a : EnclosingDisk}
    (ha : a.IsMinimum (insert p Q) R) (hc : dist p a.center = a.radius) :
    a.IsMinimum Q (insert p R) := by
  refine ⟨⟨(forget_insert ha.1).1, ?_⟩, ?_⟩
  · intro x hx
    exact (Finset.mem_insert.mp hx).elim (fun e => e ▸ hc) (ha.1.2 x)
  · intro e he
    apply ha.2
    refine ⟨fun x hx => ?_, fun x hx => he.2 x (Finset.mem_insert_of_mem hx)⟩
    exact (Finset.mem_insert.mp hx).elim (fun h => h ▸ (he.2 p (Finset.mem_insert_self p R)).le)
      (he.1 x)

/-- **Minimum enclosing disk with prescribed boundary points.** Feasibility on nonempty
finite data with at most two prescribed points gives an attained, unique minimum. On empty
data the minima are exactly the radius-zero disks, with no restriction on the center.

For insertion into a nonempty prefix `Q` with at most one prescribed point, the enlarged
minimum implies existence of the previous minimum. If the new point is outside that disk,
it lies on the enlarged minimum's boundary. The enlarged disk itself is then the unique
minimum for the old prefix with the new point prescribed as well. -/
theorem constrainedMinimumDisk_spec :
    (∀ {Q R : Finset Plane}, R.card ≤ 2 → (Q ∪ R).Nonempty →
      (∃ d : EnclosingDisk, d.Feasible Q R) → ∃! d : EnclosingDisk, d.IsMinimum Q R) ∧
    (∀ d : EnclosingDisk, d.IsMinimum ∅ ∅ ↔ d.radius = 0) ∧
    (∀ {Q R : Finset Plane} {p : Plane} {a : EnclosingDisk}, R.card ≤ 1 → Q.Nonempty →
      a.IsMinimum (insert p Q) R →
      (∃ b : EnclosingDisk, b.IsMinimum Q R) ∧
      ∀ {b : EnclosingDisk}, b.IsMinimum Q R → b.radius < dist p b.center →
        dist p a.center = a.radius ∧ a.IsMinimum Q (insert p R) ∧
          ∀ e : EnclosingDisk, e.IsMinimum Q (insert p R) → e = a) := by
  refine ⟨?_, empty_minimum, ?_⟩
  · rintro Q R _ hne ⟨d, hd⟩
    obtain ⟨a, ha⟩ := attain hne hd
    exact ⟨a, ha, fun _ h => unique_minimum hne h ha⟩
  · intro Q R p a _ hQ ha
    have hQR : (Q ∪ R).Nonempty := hQ.mono Finset.subset_union_left
    refine ⟨attain hQR (forget_insert ha.1), ?_⟩
    intro b hb hout
    have hc := boundary_of_outside hQR ha hb hout
    have hp := promoted_minimum ha hc
    exact ⟨hc, hp, fun _ h => unique_minimum (hQ.mono Finset.subset_union_left) h hp⟩

end Cslib.Algorithms.Lean.Geometry
