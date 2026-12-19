/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.WithTopology
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Separation.SeparatedNhds
import Mathlib.Tactic

/-! # The Niemytzki plane in tangent-disc coordinates -/

public noncomputable section

open Filter Set Topology TopologicalSpace

namespace Niemytzki

local notation "H" => ℝ × Ioi (0 : ℝ)

/-- **The interior of a disc tangent to the boundary.**

For a real boundary coordinate $a$ and diameter $r$, the positive-height points of the
specified set are exactly those satisfying $(u-a)^2+h^2<rh$. The marked boundary
point itself is not part of this set.

Source: W. Bielas, [*On some modifications of the Niemytzki plane*](https://arxiv.org/abs/2506.01707),
abstract only, for the tangent-disc description. The coordinate formula is derived here. -/
@[expose]
def disc (a r : ℝ) : Set H := {z | (z.1 - a) ^ 2 + (z.2.val) ^ 2 < r * z.2.val}

private theorem disc_le (a : ℝ) {r s : ℝ} (rs : r ≤ s) : disc a r ⊆ disc a s :=
  fun z h ↦ lt_of_lt_of_le h (mul_le_mul_of_nonneg_right rs z.2.prop.le)

/-- **The Niemytzki topology.**

The carrier is the disjoint union of the real boundary line and the open upper
half-plane. A set is open exactly when its positive-height part is open in the ordinary
topology of the open upper half-plane and, for each boundary point $a$ it contains, there is
$r>0$ such that it contains every point $(u,h)$ with $h>0$ and $(u-a)^2+h^2<rh$ (the open
disc of diameter $r$ tangent to the boundary at $a$).

Source: W. Bielas, [*On some modifications of the Niemytzki plane*](https://arxiv.org/abs/2506.01707),
abstract only, for the tangent-disc description. -/
@[expose, instance_reducible]
def topology : TopologicalSpace (ℝ ⊕ H) where
  IsOpen U := IsOpen (Sum.inr ⁻¹' U) ∧ ∀ a, Sum.inl a ∈ U → ∃ r > 0, disc a r ⊆ Sum.inr ⁻¹' U
  isOpen_univ := ⟨isOpen_univ, fun _ _ ↦ ⟨1, zero_lt_one, subset_univ _⟩⟩
  isOpen_inter U V h k := ⟨h.1.inter k.1, fun a ⟨ha, ka⟩ ↦ by
    obtain ⟨r, rpos, hr⟩ := h.2 a ha; obtain ⟨s, spos, hs⟩ := k.2 a ka
    exact ⟨min r s, lt_min rpos spos, fun _ hz ↦
      ⟨hr (disc_le a (min_le_left ..) hz), hs (disc_le a (min_le_right ..) hz)⟩⟩⟩
  isOpen_sUnion F h := ⟨by rw [preimage_sUnion]; exact isOpen_biUnion fun V hv ↦ (h V hv).1,
    fun a ⟨V, hv, ha⟩ ↦ by
      obtain ⟨r, rp, sub⟩ := (h V hv).2 a ha
      exact ⟨r, rp, fun z hz ↦ mem_sUnion_of_mem (sub hz) hv⟩⟩

local notation "P" => WithTopology (ℝ ⊕ H) topology
local notation "mark" => (fun a : ℝ ↦ WithTopology.toTopology topology (Sum.inl a))
local notation "up" => (fun z : H ↦ WithTopology.toTopology topology (Sum.inr z))

private lemma isOpen_iff (U : Set P) : IsOpen U ↔
    IsOpen (up ⁻¹' U) ∧ ∀ a, mark a ∈ U → ∃ r > 0, disc a r ⊆ up ⁻¹' U := Iff.rfl

private lemma open_disc (a r : ℝ) : IsOpen (disc a r) := by
  apply isOpen_lt <;> fun_prop

private lemma open_patch (a r : ℝ) (hr : 0 < r) : IsOpen ({mark a} ∪ up '' disc a r : Set P) := by
  rw [isOpen_iff]
  have eq : up ⁻¹' ({mark a} ∪ up '' disc a r) = disc a r := by ext z; simp
  rw [eq]; refine ⟨open_disc .., ?_⟩
  rintro x (h | ⟨z, _, e⟩)
  · obtain rfl : x = a := Sum.inl.inj (congrArg WithTopology.ofTopology h)
    exact ⟨r, hr, Subset.rfl⟩
  · cases e

/-- **Continuity at the interior and along tangent discs.**

A map from the Niemytzki plane to a pseudometric space is continuous if and only if its
restriction to the positive-height half-plane is ordinarily continuous and, at each
boundary point, its values throughout a sufficiently small tangent disc are as close as
desired to the boundary value.

Source: Criterion derived here. W. Bielas,
[*On some modifications of the Niemytzki plane*](https://arxiv.org/abs/2506.01707), abstract
only, describes the use of tangent discs. -/
theorem continuous_iff {Y : Type*} [PseudoMetricSpace Y] (f : P → Y) : Continuous f ↔
    Continuous (fun z ↦ f (up z)) ∧ ∀ a ε, 0 < ε → ∃ r > 0,
      ∀ z ∈ disc a r, dist (f (up z)) (f (mark a)) < ε := by
  constructor
  · intro cf; refine ⟨cf.comp (continuous_def.mpr (fun _ hu ↦ (isOpen_iff _).mp hu |>.1)), ?_⟩
    intro a ε pos
    exact (isOpen_iff _ |>.mp ((Metric.isOpen_ball (x := f (mark a)) (ε := ε)).preimage cf)).2 a
      (Metric.mem_ball_self pos)
  · rintro ⟨ci, cb⟩; apply continuous_def.mpr; intro U ou; rw [isOpen_iff]
    refine ⟨ou.preimage ci, ?_⟩; intro a ha
    obtain ⟨ε, pos, sub⟩ := Metric.isOpen_iff.mp ou _ ha
    obtain ⟨r, rp, fit⟩ := cb a ε pos
    exact ⟨r, rp, fun z hz ↦ sub (fit z hz)⟩

private def patch (a r : ℝ) : Set P := {mark a} ∪ up '' disc a r

private lemma axis {a r : ℝ} (t : Ioi (0 : ℝ)) (h : t.val < r) : (a, t) ∈ disc a r := by
  change (a - a) ^ 2 + t.val ^ 2 < r * t.val
  nlinarith [mul_pos t.prop (sub_pos.mpr h)]

/-- **The boundary part of the closure of an open set.**

If $U$ is open in the Niemytzki plane, the real coordinates of boundary points in the
closure of $U$ form a countable intersection of sets open in the ordinary real line.
This is a statement about ordinary real coordinates, not the discrete boundary topology.

Source: Derived here. W. Bielas, [*On some modifications of the Niemytzki plane*](https://arxiv.org/abs/2506.01707),
abstract only, for the tangent-disc description. -/
theorem closure_trace {U : Set P} (ou : IsOpen U) : IsGδ (mark ⁻¹' closure U) := by
  let Q (n : ℕ) := {a : ℝ | ∃ z ∈ up ⁻¹' U, z ∈ disc a (1 / ((n : ℝ) + 1))}
  have op (n) : IsOpen (Q n) := by
    have eq : Q n = ⋃ z ∈ up ⁻¹' U, {a : ℝ | z ∈ disc a (1 / ((n : ℝ) + 1))} := by ext; simp [Q]
    rw [eq]; refine isOpen_iUnion fun z ↦ isOpen_iUnion fun _ ↦ ?_
    change IsOpen {a : ℝ | (z.1 - a) ^ 2 + z.2.val ^ 2 < 1 / ((n : ℝ) + 1) * z.2.val}
    apply isOpen_lt <;> fun_prop
  refine isGδ_iff_eq_iInter_nat.mpr ⟨Q, op, ?_⟩; ext a; constructor
  · intro h; apply mem_iInter.mpr; intro n
    let r := 1 / ((n : ℝ) + 1); have rp : 0 < r := by dsimp [r]; positivity
    obtain ⟨t, ht, tu⟩ := mem_closure_iff.mp h _ (open_patch a r rp) (Or.inl rfl)
    rcases ht with eq | ⟨z, hz, rfl⟩
    · have ha : mark a ∈ U := (show t = mark a from eq) ▸ tu
      obtain ⟨s, sp, sub⟩ := (isOpen_iff _ |>.mp ou).2 a ha
      let y : Ioi (0 : ℝ) := ⟨min r s / 2, half_pos (lt_min rp sp)⟩
      have ly : y.val < min r s := half_lt_self (lt_min rp sp)
      exact ⟨(a, y), sub (axis _ (ly.trans_le (min_le_right ..))),
        axis _ (ly.trans_le (min_le_left ..))⟩
    · exact ⟨z, tu, hz⟩
  · intro h; apply mem_closure_iff.mpr; intro V ov av
    obtain ⟨s, sp, sub⟩ := (isOpen_iff _ |>.mp ov).2 a av
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt sp
    obtain ⟨z, zu, zd⟩ := mem_iInter.mp h n
    have le := mul_le_mul_of_nonneg_right hn.le z.2.prop.le
    exact ⟨up z, sub (show z ∈ disc a s from lt_of_lt_of_le zd le), zu⟩

private lemma overlap {a b r : ℝ} {z : H} (p : z ∈ disc a 1) (q : z ∈ disc b r) (hr : r ≤ 1) :
    (a - b) ^ 2 < 4 * r := by
  change (z.1 - a) ^ 2 + z.2.val ^ 2 < 1 * z.2.val at p
  change (z.1 - b) ^ 2 + z.2.val ^ 2 < r * z.2.val at q
  have y : 0 < z.2.val := z.2.prop
  have yr : z.2.val < r := by
    by_contra! bad; nlinarith [sq_nonneg (z.1 - b), mul_le_mul_of_nonneg_right bad y.le]
  nlinarith [sq_nonneg z.2.val, sq_nonneg ((z.1 - a) + (z.1 - b)),
    mul_le_mul_of_nonneg_right hr y.le]

private lemma surrounding {K : Set ℝ} (k : IsClosed K) : ∃ U : Set P,
    IsOpen U ∧ mark '' K ⊆ U ∧ mark ⁻¹' closure U ⊆ K := by
  let U := ⋃ a ∈ K, patch a 1
  refine ⟨U, isOpen_iUnion fun _ ↦ isOpen_iUnion (fun _ ↦ open_patch _ _ zero_lt_one), ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩; exact mem_iUnion₂.mpr ⟨a, ha, Or.inl rfl⟩
  · intro b hit; by_contra miss
    obtain ⟨ε, pos, ball⟩ := Metric.isOpen_iff.mp k.isOpen_compl b miss
    let r := min 1 (ε ^ 2 / 4); have rp : 0 < r := lt_min zero_lt_one (by positivity)
    obtain ⟨t, tb, tu⟩ := mem_closure_iff.mp hit _ (open_patch b r rp) (Or.inl rfl)
    obtain ⟨a, ak, ta⟩ := mem_iUnion₂.mp tu
    have far : ε ≤ |a - b| := le_of_not_gt (fun h ↦ ball (show a ∈ Metric.ball b ε from h) ak)
    rcases ta with ha | ⟨z, za, rfl⟩
    · obtain rfl : t = mark a := ha; rcases tb with e | ⟨_, _, e⟩
      · exact miss ((Sum.inl.inj (congrArg WithTopology.ofTopology e) : a = b) ▸ ak)
      · cases e
    · rcases tb with e | ⟨z', zb, e⟩
      · cases e
      · obtain rfl : z' = z := Sum.inr.inj (congrArg WithTopology.ofTopology e)
        have := overlap za zb (min_le_left ..); have rr : r ≤ ε ^ 2 / 4 := min_le_right ..
        nlinarith [sq_abs (a - b), mul_self_le_mul_self pos.le far]

private lemma cover {A B G : Set ℝ} (gg : IsGδ G) (a : Disjoint A G) (b : B ⊆ G) :
    HasSeparatingCover (mark '' A) (mark '' B) := by
  obtain ⟨O, op, eq⟩ := gg.eq_iInter_nat
  choose U ou sub trace using fun n ↦ surrounding (op n).isClosed_compl
  refine ⟨U, ?_, fun n ↦ ⟨ou n, ?_⟩⟩
  · rintro _ ⟨x, xa, rfl⟩; have no : x ∉ ⋂ n, O n := eq ▸ disjoint_left.mp a xa
    simp only [mem_iInter, not_forall] at no; obtain ⟨n, hn⟩ := no
    exact mem_iUnion.mpr ⟨n, sub n ⟨x, hn, rfl⟩⟩
  · apply disjoint_left.mpr; rintro _ hx ⟨x, xb, rfl⟩
    exact trace n hx (mem_iInter.mp (eq ▸ b xb) n)

private lemma envelopes (A B : Set ℝ) : SeparatedNhds (mark '' A) (mark '' B) ↔
    ∃ G J : Set ℝ, IsGδ G ∧ IsGδ J ∧ A ⊆ G ∧ B ⊆ J ∧ Disjoint A J ∧ Disjoint B G := by
  constructor
  · rintro ⟨U, V, ou, ov, au, bv, dis⟩
    refine ⟨_, _, closure_trace ou, closure_trace ov, fun x h ↦ subset_closure (au ⟨x, h, rfl⟩),
      fun x h ↦ subset_closure (bv ⟨x, h, rfl⟩), ?_, ?_⟩
    · exact disjoint_left.mpr fun x hx c ↦
        disjoint_left.mp (dis.closure_right ou) (au ⟨x, hx, rfl⟩) c
    · exact disjoint_left.mpr fun x hx c ↦
        disjoint_left.mp (dis.closure_left ov) c (bv ⟨x, hx, rfl⟩)
  · rintro ⟨G, J, g, h, ag, bh, ah, bg⟩
    exact hasSeparatingCovers_iff_separatedNhds.mp ⟨cover h ah bh, cover g bg ag⟩

private lemma relative {D A : Set ℝ} (ad : A ⊆ D) : IsGδ ((Subtype.val : D → ℝ) ⁻¹' A) ↔
    ∃ G : Set ℝ, IsGδ G ∧ A ⊆ G ∧ D ∩ G ⊆ A := by
  constructor
  · intro h; obtain ⟨O, op, eq⟩ := h.eq_iInter_nat
    choose U u vu using fun n ↦ isOpen_induced_iff.mp (op n)
    refine ⟨⋂ n, U n, .iInter_of_isOpen u, ?_, ?_⟩
    · intro x ha; let t : D := ⟨x, ad ha⟩
      have all := mem_iInter.mp (eq ▸ (show t ∈ Subtype.val ⁻¹' A from ha))
      exact mem_iInter.mpr fun n ↦ (show t ∈ Subtype.val ⁻¹' U n from vu n ▸ all n)
    · rintro x ⟨xd, xg⟩; let t : D := ⟨x, xd⟩
      have all : t ∈ ⋂ n, O n := mem_iInter.mpr fun n ↦ vu n ▸ (mem_iInter.mp xg n : t ∈ _)
      exact (show t ∈ Subtype.val ⁻¹' A from eq ▸ all)
  · rintro ⟨G, g, sub, rev⟩; convert g.preimage (continuous_subtype_val (p := (· ∈ D))) using 1
    ext x; exact ⟨fun h ↦ sub h, fun h ↦ rev ⟨x.prop, h⟩⟩

/-- **Open separation of two sets of boundary marks.**

Two sets of labelled boundary points have disjoint open neighborhoods in the whole
Niemytzki plane exactly when each label set has an ordinary real $G_\delta$ envelope
missing the other set. The envelopes may intersect away from the marks.
Equivalently, the sets must be disjoint
and both be relatively $G_\delta$ in their union with its ordinary topology.

Source: Open-separation test derived here. W. Bielas,
[*On some modifications of the Niemytzki plane*](https://arxiv.org/abs/2506.01707), abstract
only, for tangent-disc terminology. -/
theorem open_marks (A B : Set ℝ) :
    (SeparatedNhds (mark '' A) (mark '' B) ↔
      ∃ G J : Set ℝ, IsGδ G ∧ IsGδ J ∧ A ⊆ G ∧ B ⊆ J ∧ Disjoint A J ∧ Disjoint B G) ∧
    (SeparatedNhds (mark '' A) (mark '' B) ↔ Disjoint A B ∧
      IsGδ ((Subtype.val : (A ∪ B : Set ℝ) → ℝ) ⁻¹' A) ∧
      IsGδ ((Subtype.val : (A ∪ B : Set ℝ) → ℝ) ⁻¹' B)) := by
  refine ⟨envelopes .., (envelopes ..).trans ⟨?_, ?_⟩⟩
  · rintro ⟨G, J, g, j, ag, bj, aj, bg⟩
    refine ⟨aj.mono_right bj, (relative subset_union_left).mpr ⟨G, g, ag, ?_⟩,
      (relative subset_union_right).mpr ⟨J, j, bj, ?_⟩⟩
    · rintro x ⟨h, hx⟩; exact h.resolve_right fun b ↦ disjoint_left.mp bg b hx
    · rintro x ⟨h, hx⟩; exact h.resolve_left fun a ↦ disjoint_left.mp aj a hx
  · rintro ⟨dj, ra, rb⟩
    obtain ⟨G, g, ag, ga⟩ := (relative subset_union_left).mp ra
    obtain ⟨J, j, bj, jb⟩ := (relative subset_union_right).mp rb
    exact ⟨G, J, g, j, ag, bj,
      disjoint_left.mpr fun x a h ↦ disjoint_left.mp dj a (jb ⟨Or.inl a,h⟩),
      disjoint_left.mpr fun x b h ↦ disjoint_left.mp dj (ga ⟨Or.inr b,h⟩) b⟩

end Niemytzki
