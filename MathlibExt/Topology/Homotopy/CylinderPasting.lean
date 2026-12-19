/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The pasting topology and the cylinder subspace topology

The parameter space for the pasting map may be any pointed space. For the unit interval we
compare the two topologies via descending sequences of relatively closed subsets of the side.

## References

* A. Hatcher, *Algebraic Topology*, author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0,
  p. 14, and Appendix, proof of Proposition A.18 and the following example, pp. 533–534.
  Page numbers here are those of that edition.
-/

public noncomputable section
open Set Topology Filter Function
open scoped unitInterval

namespace Topology.CylinderPasting
variable {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]

/-- **The subspace made from a base slice and a side.** For a parameter space with chosen
point $o$ and a subspace $A$ of $X$, take the points $(t, x)$ with $t=o$ or $x\in A$,
with their subspace topology in the ordinary product.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, example after Proposition A.18, p. 534, for an interval parameter.
The pointed parameter space formulation is given here. -/
abbrev Locus (o : T) (A : Set X) := {z : T × X // z.1 = o ∨ z.2 ∈ A}

variable (o : T) (A : Set X)
private def bottom (x : X) : Locus o A := ⟨(o, x), Or.inl rfl⟩
private def side (p : T × A) : Locus o A := ⟨(p.1, p.2.val), Or.inr p.2.2⟩

/-- **Pasting the two pieces of a cylinder subspace.** The disjoint union of the base $X$
and $T\times A$ maps onto the union of the base slice and side in $T\times X$. Its quotient
topology is the topology obtained by pasting the pieces at $A$; the target here instead
carries the ordinary subspace topology, so this surjection need not be a quotient map.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, example following Proposition A.18, p. 534, for the interval case.
The comparison map for a general pointed parameter space is written here. -/
def paste : C(X ⊕ (T × A), Locus o A) where
  toFun := Sum.elim (bottom o A) (side o A)
  continuous_toFun := continuous_sum_dom.mpr
    ⟨(continuous_const.prodMk continuous_id).subtype_mk _,
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

@[simp] theorem paste_base (x : X) : (paste o A (.inl x)).val = (o, x) := by rfl
@[simp] theorem paste_side (t : T) (a : A) : (paste o A (.inr (t, a))).val = (t, a.val) := by rfl

private theorem surj : Surjective (paste o A) := by
  rintro ⟨⟨t, x⟩, rfl | ha⟩
  · exact ⟨.inl x, rfl⟩
  · exact ⟨.inr (t, ⟨x, ha⟩), rfl⟩

private theorem side_emb : IsEmbedding (side o A) :=
  IsEmbedding.of_comp_iff IsEmbedding.subtypeVal |>.mp
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)

private theorem bottom_closed (ho : IsClosed ({o} : Set T)) {D : Set X} (hD : IsClosed D) :
    IsClosed (bottom o A '' D) := by
  have e : bottom o A '' D = Subtype.val ⁻¹' (({o} : Set T) ×ˢ D) := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨rfl, hx⟩
    · rintro ⟨ht, hx⟩; exact ⟨z.val.2, hx, Subtype.ext (Prod.ext ht.symm rfl)⟩
  exact e ▸ (ho.prod hD).preimage continuous_subtype_val

omit [TopologicalSpace X] [TopologicalSpace T] in
private theorem bottom_trace {B : Set (T × A)} {D : Set X}
    (compat : ∀ a : A, (o, a) ∈ B ↔ a.val ∈ D) :
    bottom o A ⁻¹' (bottom o A '' D ∪ side o A '' B) = D := by
  ext x; constructor
  · rintro (⟨y, hy, e⟩ | ⟨⟨t, a⟩, ha, e⟩)
    · exact (show y = x from congrArg (fun z : Locus o A ↦ z.val.2) e) ▸ hy
    · have et : t = o := congrArg (fun z : Locus o A ↦ z.val.1) e
      have ex : a.val = x := congrArg (fun z : Locus o A ↦ z.val.2) e
      subst t; exact ex ▸ (compat a).mp ha
  · exact fun hx ↦ Or.inl ⟨x, hx, rfl⟩

private theorem side_trace {B : Set (T × A)} {D : Set X}
    (compat : ∀ a : A, (o, a) ∈ B ↔ a.val ∈ D) :
    side o A ⁻¹' (bottom o A '' D ∪ side o A '' B) = B := by
  ext ⟨t, a⟩; constructor
  · rintro (⟨x, hx, e⟩ | ⟨p, hp, e⟩)
    · have et : o = t := congrArg (fun z : Locus o A ↦ z.val.1) e
      have ex : x = a.val := congrArg (fun z : Locus o A ↦ z.val.2) e
      subst t; exact (compat a).mpr (ex ▸ hx)
    · exact (side_emb o A).injective e ▸ hp
  · exact fun hp ↦ Or.inr ⟨_, hp, rfl⟩

private theorem quotient_iff_closed_pasting : IsQuotientMap (paste o A) ↔
    ∀ (D : Set X) (B : Set (T × A)), IsClosed D → IsClosed B →
      (∀ a : A, (o, a) ∈ B ↔ a.val ∈ D) → IsClosed (bottom o A '' D ∪ side o A '' B) := by
  constructor
  · intro q D B hd hb ha; apply q.isClosed_preimage.mp
    rw [isClosed_sum_iff]; unfold paste; change
      IsClosed (bottom o A ⁻¹' (bottom o A '' D ∪ side o A '' B)) ∧
      IsClosed (side o A ⁻¹' (bottom o A '' D ∪ side o A '' B))
    rw [bottom_trace o A ha, side_trace o A ha]; exact ⟨hd, hb⟩
  · intro h; refine isQuotientMap_iff_isClosed.mpr ⟨surj o A, fun S ↦ ⟨fun hS ↦ hS.preimage
      (paste o A).continuous, fun hS ↦ ?_⟩⟩
    rcases isClosed_sum_iff.mp hS with ⟨hd, hb⟩
    have hc := h (bottom o A ⁻¹' S) (side o A ⁻¹' S) hd hb (fun _ ↦ Iff.rfl)
    convert hc using 1; ext z; constructor
    · intro hz; obtain ⟨x | p, rfl⟩ := surj o A z
      exacts [Or.inl ⟨_, hz, rfl⟩, Or.inr ⟨_, hz, rfl⟩]
    · rintro (⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩) <;> assumption

-- The embedding of the side already detects closedness at its own points; the only
-- possible extra limits are along the base. Give those the smallest compatible closed trace.
private theorem quotient_iff_limits (ho : IsClosed ({o} : Set T)) : IsQuotientMap (paste o A) ↔
    ∀ (B : Set (T × A)), IsClosed B → ∀ x, bottom o A x ∈ closure (side o A '' B) →
      x ∈ closure (Subtype.val '' {a : A | (o, a) ∈ B}) := by
  rw [quotient_iff_closed_pasting]; constructor
  · intro h B hB x hx
    let S : Set A := {a | (o, a) ∈ B}
    have closedS : IsClosed S := hB.preimage (continuous_const.prodMk continuous_id)
    let D := closure (Subtype.val '' S)
    have compat (a : A) : (o, a) ∈ B ↔ a.val ∈ D := by
      change a ∈ S ↔ a ∈ Subtype.val ⁻¹' closure (Subtype.val '' S)
      rw [← IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, closedS.closure_eq]
    have closed := h D B isClosed_closure hB compat
    have hz := closure_minimal (subset_union_right (s := bottom o A '' D)) closed hx
    change x ∈ D; rw [← bottom_trace o A compat]; exact hz
  · intro h D B hD hB ha
    rw [← closure_subset_iff_isClosed, closure_union, (bottom_closed o A ho hD).closure_eq]
    apply union_subset subset_union_left; intro z hz
    obtain ⟨x | p, rfl⟩ := surj o A z
    · apply Or.inl; refine ⟨x, ?_, rfl⟩
      exact closure_minimal (image_subset_iff.mpr fun a h ↦ (ha a).mp h) hD (h B hB x hz)
    · apply Or.inr; refine ⟨p, ?_, rfl⟩
      rw [← hB.closure_eq, (side_emb o A).closure_eq_preimage_closure_image]; exact hz

-- Work with a compact shrinking collar. Its projections to A are closed, whether or not
-- A is closed in X. Images of subsets of A below always mean the subtype inclusion.
private def radius (n : ℕ) : I := ⟨1 / ((n : ℝ) + 1), by positivity,
  (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
private theorem radius_pos (n : ℕ) : 0 < radius n := by change (0 : ℝ) < 1 / _; positivity
private theorem radius_anti : Antitone radius := by
  intro n m h; change 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1)
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
private theorem radius_lim : Tendsto radius atTop (𝓝 0) :=
  tendsto_subtype_rng.mpr (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private def traces (B : Set (I × A)) (n : ℕ) : Set A :=
  {a | ∃ t ≤ radius n, (t, a) ∈ B}
private theorem traces_closed {B : Set (I × A)} (hB : IsClosed B) (n : ℕ) :
    IsClosed (traces A B n) := by
  let Z := (Iic (radius n) : Set I)
  let f (p : Z × A) : I × A := (p.1.val, p.2)
  have : Continuous f := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have e : traces A B n = Prod.snd '' (f ⁻¹' B) := by
    ext a; constructor
    · rintro ⟨t, ht, h⟩; exact ⟨(⟨t, ht⟩, a), h, rfl⟩
    · rintro ⟨⟨t, a⟩, hb, rfl⟩; exact ⟨t.val, t.2, hb⟩
  have : CompactSpace Z := isCompact_iff_compactSpace.mp isClosed_Iic.isCompact
  rw [e]; exact isClosedMap_snd_of_compactSpace _ (hB.preimage ‹Continuous f›)
private theorem traces_inter {B : Set (I × A)} (hB : IsClosed B) :
    ⋂ n, traces A B n = {a | ((0 : I), a) ∈ B} := by
  ext a; constructor
  · intro h; choose t ht hb using mem_iInter.mp h
    have lim : Tendsto t atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds radius_lim (fun n ↦ bot_le) ht
    exact hB.mem_of_tendsto (lim.prodMk_nhds (tendsto_const_nhds (x := a))) (.of_forall hb)
  · exact fun h ↦ mem_iInter.mpr fun n ↦ ⟨0, bot_le, h⟩

private theorem bottom_lim_iff (B : Set (I × A)) (x : X) :
    bottom 0 A x ∈ closure (side 0 A '' B) ↔ ∀ n, x ∈ closure (Subtype.val '' traces A B n) := by
  rw [closure_subtype, image_image]; constructor
  · intro h n; apply mem_closure_iff_nhds.mpr; intro V hV
    have near : Iio (radius n) ×ˢ V ∈ 𝓝 ((0 : I), x) :=
      prod_mem_nhds (Iio_mem_nhds (radius_pos n)) hV
    obtain ⟨_, ⟨ht, hv⟩, ⟨⟨t, a⟩, hb, rfl⟩⟩ := mem_closure_iff_nhds.mp h _ near
    exact ⟨a.val, hv, a, ⟨t, ht.le, hb⟩, rfl⟩
  · intro h; apply mem_closure_iff_nhds.mpr; intro W hW
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    have hev : ∀ᶠ n in atTop, radius n ∈ Metric.ball 0 r := radius_lim (Metric.ball_mem_nhds _ hr)
    obtain ⟨n, hn⟩ := hev.exists
    obtain ⟨_, hv, ⟨a, ⟨t, ht, hb⟩, rfl⟩⟩ := mem_closure_iff_nhds.mp (h n) _ hV
    refine ⟨(t, a.val), hUV ⟨hrU ?_, hv⟩, ⟨(t, a), hb, rfl⟩⟩
    have dist0 (s : I) : dist s 0 = (s : ℝ) := by
      change |(s : ℝ) - 0| = _; rw [sub_zero, abs_of_nonneg s.2.1]
    change dist t 0 < r; rw [dist0]; change dist (radius n) 0 < r at hn
    rw [dist0] at hn; exact (show (t : ℝ) ≤ radius n from ht).trans_lt hn

-- Realize an arbitrary descending closed sequence as a closed subset of the side. At
-- height radius n it contains the full nth set, and at height zero exactly the intersection.
private def staircase (F : ℕ → Set A) : Set (I × A) :=
  ⋂ n, (Prod.fst ⁻¹' Ici (radius n)) ∪ (Prod.snd ⁻¹' F n)
private theorem staircase_closed {F : ℕ → Set A} (hF : ∀ n, IsClosed (F n)) :
    IsClosed (staircase A F) := isClosed_iInter fun n ↦
  (isClosed_Ici.preimage continuous_fst).union ((hF n).preimage continuous_snd)
omit [TopologicalSpace X] in
private theorem staircase_zero (F : ℕ → Set A) :
    {a | ((0 : I), a) ∈ staircase A F} = ⋂ n, F n := by
  ext a; simp only [staircase, mem_ofPred_eq, mem_iInter, mem_union, mem_preimage, mem_Ici,
    not_le.mpr (radius_pos _), false_or]
omit [TopologicalSpace X] in
private theorem staircase_level {F : ℕ → Set A} (h : Antitone F) (n : ℕ) :
    F n ⊆ traces A (staircase A F) n := by
  intro a ha; refine ⟨radius n, le_rfl, mem_iInter.mpr fun m ↦ ?_⟩
  exact (le_total n m).elim (fun hn ↦ Or.inl (radius_anti hn)) (fun hm ↦ Or.inr (h hm ha))

/-- **When is the cylinder subspace topology obtained by pasting its two pieces?**
Let $A$ be any subspace of $X$. The base and side maps together are a quotient map onto
their union in $[0, 1]\times X$ exactly when taking closure in $X$ commutes with countable
decreasing intersections of relatively closed sets of $A$. No separation or countability
hypothesis on $X$ is required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, example after Proposition A.18, p. 534, for the distinction between
the two topologies. The descending closed-set criterion is derived here. -/
theorem isQuotientMap_iff_closure_iInter : IsQuotientMap (paste (0 : I) A) ↔
    ∀ F : ℕ → Set A, Antitone F → (∀ n, IsClosed (F n)) →
      (⋂ n, closure (Subtype.val '' F n)) = closure (Subtype.val '' (⋂ n, F n)) := by
  rw [quotient_iff_limits _ _ isClosed_singleton]; constructor
  · intro h F hf hc; apply Subset.antisymm _ (subset_iInter fun n ↦
      closure_mono (image_mono (iInter_subset F n)))
    intro x hx; rw [← staircase_zero A F]; apply h _ (staircase_closed A hc)
    exact (bottom_lim_iff A _ x).mpr fun n ↦ closure_mono (image_mono (staircase_level A hf n))
      (mem_iInter.mp hx n)
  · intro h B hc x hx
    rw [← traces_inter A hc, ← h _ _ (traces_closed A hc)]
    · exact mem_iInter.mpr ((bottom_lim_iff A _ x).mp hx)
    · rintro n m h a ⟨t, ht, hb⟩; exact ⟨t, ht.trans (radius_anti h), hb⟩

/-- **Closed subspaces admit cylinder pasting.** Let $T$ be any parameter space with a
chosen point $o$. If the subspace $A$ is closed in $X$, the subspace topology on the union of
the base slice and the side is the quotient topology from the two pieces: the pasting map is
a quotient map.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, p. 14, for pasting the two closed cylinder pieces when
$A$ is closed, as recalled in the proof of Proposition A.18, p. 533. The extension to an
arbitrary pointed parameter space is derived here. -/
theorem isQuotientMap_of_isClosed (ha : IsClosed A) : IsQuotientMap (paste o A) := by
  apply (quotient_iff_closed_pasting o A).mpr; intro D B hD hB compat
  have hc : IsClosed ((Prod.map id Subtype.val : T × A → T × X) '' B) :=
    (IsClosedEmbedding.id.prodMap ha.isClosedEmbedding_subtypeVal).isClosedMap _ hB
  have eq : side o A '' B = Subtype.val ⁻¹' ((Prod.map id Subtype.val : T × A → T × X) '' B) := by
    ext z; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, h⟩; exact ⟨p, hp, Subtype.ext h⟩
  -- Enlarging the bottom piece to the closure of the base slice adds only points of the
  -- side: a closed side trace is stable under specialization from the chosen point.
  have e : bottom o A '' D ∪ side o A '' B =
      Subtype.val ⁻¹' (closure ({o} : Set T) ×ˢ D) ∪ side o A '' B := by
    apply Subset.antisymm
    · apply union_subset_union_left
      rintro _ ⟨x, hx, rfl⟩; exact ⟨subset_closure rfl, hx⟩
    · apply union_subset _ subset_union_right
      rintro ⟨⟨t, x⟩, h | h⟩ ⟨ht, hx⟩
      · left; exact ⟨x, hx, Subtype.ext (Prod.ext h.symm rfl)⟩
      · right; refine ⟨(t, ⟨x, h⟩), ?_, rfl⟩
        have hob : (o, (⟨x, h⟩ : A)) ∈ B := (compat ⟨x, h⟩).mpr hx
        exact ((specializes_iff_mem_closure.mpr ht).prod specializes_rfl).mem_closed hB hob
  rw [e, eq]
  exact ((isClosed_closure.prod hD).preimage continuous_subtype_val).union
    (hc.preimage continuous_subtype_val)

/-- **Cylinder pasting in a sequential Hausdorff space.** In a Hausdorff
sequential space $X$, the bottom and the side give the quotient topology on their union
in $[0, 1]\times X$ if and only if $A$ is closed in $X$. In particular this applies to every
metrizable ambient space. The separation hypothesis is on the ambient space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, example after Proposition A.18, p. 534, for failure in the
half-open interval example. The general sequential criterion and proof are derived here. -/
theorem isQuotientMap_iff_isClosed [T2Space X] [SequentialSpace X] :
    IsQuotientMap (paste (0 : I) A) ↔ IsClosed A := by
  refine ⟨fun h ↦ IsSeqClosed.isClosed ?_, isQuotientMap_of_isClosed _ A⟩
  intro u x hu hux
  by_contra hx
  let F (n : ℕ) : Set A := Subtype.val ⁻¹' insert x (u '' Ici n)
  have tail (n : ℕ) : range (fun k ↦ u (k + n)) = u '' Ici n := by
    ext y; constructor
    · rintro ⟨k, rfl⟩; exact ⟨k + n, by simp, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨k - n, congrArg u (Nat.sub_add_cancel hk)⟩
  have hc (n : ℕ) : IsClosed (F n) := by
    apply IsClosed.preimage continuous_subtype_val
    rw [← tail]; exact (hux.comp (tendsto_add_atTop_nat n)).isCompact_insert_range.isClosed
  have hanti : Antitone F := fun _ _ h ↦ preimage_mono
    (insert_subset_insert (image_mono (Ici_subset_Ici.mpr h)))
  have hlim (n : ℕ) : x ∈ closure (Subtype.val '' F n) := by
    apply mem_closure_of_tendsto hux; filter_upwards [eventually_ge_atTop n] with k hk
    exact ⟨⟨u k, hu k⟩, Or.inr ⟨k, hk, rfl⟩, rfl⟩
  have empty : (⋂ n, F n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr; intro a ha
    have ne : x ≠ a.val := fun eq ↦ hx (eq.symm ▸ a.2)
    obtain ⟨n, hn⟩ := eventually_atTop.mp (hux (isOpen_ne.mem_nhds ne))
    rcases mem_iInter.mp ha n with e | ⟨k, hk, ek⟩
    · exact ne e.symm
    · exact hn k hk ek
  have key := (isQuotientMap_iff_closure_iInter A).mp h F hanti hc
  rw [empty, image_empty, closure_empty] at key
  exact (show x ∈ (∅ : Set X) from key ▸ mem_iInter.mpr hlim)

/-- **Countably compact sides admit interval pasting in a regular space.**
Let $A$ be a countably compact subspace of a regular space $X$, and let $I=[0,1]$.
The canonical map from $X\sqcup(I\times A)$ onto $(\{0\}\times X)\cup(I\times A)$,
with the subspace topology from $I\times X$, is a quotient map. The side $A$ need not
be closed in $X$.

Source: This sufficient condition is derived here for the topology comparison in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, example following Proposition A.18, p. 534. -/
theorem isQuotientMap_of_countablyCompact [RegularSpace X] (hc : IsCountablyCompact A) :
    IsQuotientMap (paste (0 : I) A) := by
  refine (isQuotientMap_iff_closure_iInter A).mpr fun F hF hcl ↦ ?_
  apply Subset.antisymm _ (subset_iInter fun n ↦ closure_mono (image_mono (iInter_subset F n)))
  intro x hx; apply mem_closure_iff_nhds.mpr; intro U hU
  obtain ⟨V, hV, hVcl, hVU⟩ := exists_mem_nhds_isClosed_subset hU
  have choosePoint (n : ℕ) : ∃ a : A, a.val ∈ V ∧ a ∈ F n := by
    obtain ⟨_, hv, ⟨a, ha, rfl⟩⟩ := mem_closure_iff_nhds.mp (mem_iInter.mp hx n) _ hV
    exact ⟨a, hv, ha⟩
  choose a haV haF using choosePoint
  obtain ⟨b, _, hb⟩ := (isCountablyCompact_iff_isCountablyCompact_univ.mp hc).seq_clusterPt a
    (.of_forall fun _ ↦ trivial)
  have hVb : b.val ∈ V := (hVcl.preimage continuous_subtype_val).mem_of_mapClusterPt hb
    (.of_forall haV)
  refine ⟨b.val, hVU hVb, b, mem_iInter.mpr fun n ↦ (hcl n).mem_of_mapClusterPt hb ?_, rfl⟩
  filter_upwards [eventually_ge_atTop n] with k hk; exact hF hk (haF k)

/-- **The two cylinder topologies differ for the half-open interval.** In the unit square,
keep the bottom and the side above the positive half-open interval. The points with zero
time or time strictly less than their space coordinate form a set open on both pieces
but not in the subspace topology. Consequently the pasting surjection is not quotient.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, example after Proposition A.18, p. 534. Time is the first coordinate
here. -/
theorem halfOpen_witness :
    let A := Ioi (0 : I)
    let W := {p : Locus (0 : I) A | p.val.1 < p.val.2 ∨ p.val.1 = 0}
    IsOpen (paste 0 A ⁻¹' W) ∧ ¬ IsOpen W ∧ ¬ IsQuotientMap (paste (0 : I) A) := by
  dsimp only
  let A := Ioi (0 : I)
  let W := {p : Locus (0 : I) A | p.val.1 < p.val.2 ∨ p.val.1 = 0}
  have hp : IsOpen (paste 0 A ⁻¹' W) := by
    apply isOpen_sum_iff.mpr
    constructor
    · convert isOpen_univ (X := I) using 1; exact eq_univ_of_forall fun _ ↦ Or.inr rfl
    · convert (isOpen_lt (continuous_fst : Continuous (Prod.fst : I × A → I))
        (continuous_subtype_val.comp continuous_snd)) using 1
      ext ⟨t, a⟩; change (t < a.val ∨ t = 0) ↔ t < a.val
      exact ⟨fun h ↦ h.elim id (fun e ↦ e ▸ a.2), Or.inl⟩
  have hw : ¬ IsOpen W := by
    intro h
    let diag (t : I) : Locus (0 : I) A := ⟨(t, t), (eq_or_lt_of_le (show 0 ≤ t from bot_le)).imp
      Eq.symm id⟩
    have hd : Continuous diag := (continuous_id.prodMk continuous_id).subtype_mk _
    have hit : ∀ᶠ n in atTop, diag (radius n) ∈ W :=
      ((hd.tendsto 0).comp radius_lim) (h.mem_nhds (show diag 0 ∈ W from Or.inr rfl))
    obtain ⟨n, hn⟩ := hit.exists
    exact hn.elim (lt_irrefl _) (radius_pos n).ne'
  exact ⟨hp, hw, fun h ↦ hw (h.isOpen_preimage.mp hp)⟩

end Topology.CylinderPasting
