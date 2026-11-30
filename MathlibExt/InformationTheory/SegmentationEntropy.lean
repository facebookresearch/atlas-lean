/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition
public import MathlibExt.InformationTheory.InformationMeasures

/-!
# Entropy of interval segmentations

A uniform position, rather than a uniform block, supplies the probability law. The union
of two sets of boundaries gives the joint observation up to an injective relabeling.
All entropies are in bits. Position `t : Fin n` corresponds to position `t + 1` in the
one-based interval convention. The geometry also makes sense for `n = 0`; the probability
statements require a nonempty sequence.

Source: N. Haiminen, H. Mannila and E. Terzi, *Comparing segmentations by applying randomization
techniques*, BMC Bioinformatics 8:171 (2007), Methods, “Comparing segmentations”, Lemma 1.
<https://doi.org/10.1186/1471-2105-8-171>.
-/

@[expose] public section

namespace Composition
namespace Segmentation

open InformationTheory
open scoped ENNReal

variable {n : ℕ}

/-- The common refinement obtained by taking the union of the boundary sets, endpoints included. -/
def refinement (P Q : Composition n) : Composition n :=
  (⟨P.boundaries ∪ Q.boundaries, Finset.mem_union_left _ P.toCompositionAsSet.zero_mem,
    Finset.mem_union_left _ P.toCompositionAsSet.getLast_mem⟩ : CompositionAsSet n).toComposition

@[simp] theorem refinement_boundaries (P Q : Composition n) :
    (refinement P Q).boundaries = P.boundaries ∪ Q.boundaries :=
  CompositionAsSet.toComposition_boundaries _

private theorem boundaries_injective : Function.Injective (@Composition.boundaries n) :=
  fun _ _ h ↦ (compositionEquiv n).injective (CompositionAsSet.ext h)

theorem refinement_comm (P Q : Composition n) : refinement P Q = refinement Q P :=
  boundaries_injective (by simp [Finset.union_comm])

private theorem threshold (P : Composition n) (t : Fin n) (j : Fin (P.length + 1)) :
    (P.boundary j).val ≤ t.val ↔ j.val ≤ (P.index t).val := by
  change P.sizeUpTo j ≤ t.val ↔ _
  constructor
  · intro h
    by_contra! hn
    exact (P.lt_sizeUpTo_index_succ t).not_ge <|
      (P.monotone_sizeUpTo (show (P.index t).val + 1 ≤ j.val from hn)).trans h
  · intro h
    exact (P.monotone_sizeUpTo h).trans (P.sizeUpTo_index_le t)

private theorem same_index (P : Composition n) (s t : Fin n) :
    P.index s = P.index t ↔ ∀ b ∈ P.boundaries, (b.val ≤ s.val ↔ b.val ≤ t.val) := by
  constructor
  · intro h b hb
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hb
    change (P.boundary j).val ≤ s.val ↔ (P.boundary j).val ≤ t.val
    rw [threshold, threshold, h]
  · intro h
    have cut (x : Fin n) : P.boundary (P.index x).castSucc ∈ P.boundaries :=
      Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
    apply Fin.ext
    apply le_antisymm
    · exact (threshold P t _).mp ((h _ (cut s)).mp (P.sizeUpTo_index_le s))
    · exact (threshold P s _).mp ((h _ (cut t)).mpr (P.sizeUpTo_index_le t))

/-- Two positions lie in the same union interval exactly when they lie in the same two
parent intervals. This excludes both splitting a positive joint cell and merging distinct ones. -/
theorem refinement_index_eq_iff (P Q : Composition n) (s t : Fin n) :
    (refinement P Q).index s = (refinement P Q).index t ↔
      Q.index s = Q.index t ∧ P.index s = P.index t := by
  simp only [same_index, refinement_boundaries, Finset.mem_union]
  grind

/-- For a segmentation `P` of `n > 0` positions, sample one position uniformly and return its
block index in `P`. The blocks themselves need not be equally likely. -/
noncomputable def segmentLaw [NeZero n] (P : Composition n) : PMF (Fin P.length) :=
  (PMF.uniformFintype (Fin n)).map P.index

/-- For segmentations `P` and `Q` of the same `n > 0` positions, sample one position uniformly.
Return the pair of block indices at that position, in the order `(Q.index, P.index)`. -/
noncomputable def jointLaw [NeZero n] (P Q : Composition n) : PMF (Fin Q.length × Fin P.length) :=
  (PMF.uniformFintype (Fin n)).map fun t ↦ (Q.index t, P.index t)

private theorem fiber_mass [NeZero n] {α : Type*} [DecidableEq α]
    (f : Fin n → α) (a : α) :
    ((PMF.uniformFintype (Fin n)).map f) a =
      ((Finset.univ.filter fun t ↦ f t = a).card : ℝ≥0∞) / n := by
  classical
  simp only [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply, Fintype.card_fin,
    div_eq_mul_inv]
  calc
    _ = ∑ t ∈ Finset.univ.filter (fun t ↦ f t = a), (n : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun t _ ↦ by by_cases h : f t = a <;> simp_all [eq_comm]
    _ = _ := by simp

private theorem index_iff (P : Composition n) (t : Fin n) (i : Fin P.length) :
    P.index t = i ↔ P.sizeUpTo i ≤ t.val ∧ t.val < P.sizeUpTo (i.val + 1) :=
  eq_comm.trans (P.mem_range_embedding_iff'.symm.trans P.mem_range_embedding_iff)

private theorem interval_count (lo hi : ℕ) (h : hi ≤ n) :
    (Finset.univ.filter fun t : Fin n ↦ lo ≤ t.val ∧ t.val < hi).card = hi - lo := by
  have he : (Finset.univ.filter fun t : Fin n ↦ lo ≤ t.val ∧ t.val < hi).map Fin.valEmbedding =
      Finset.Ico lo hi := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    exact ⟨fun ⟨_, h, e⟩ ↦ e ▸ h, fun hx ↦ ⟨⟨x, hx.2.trans_le h⟩, hx, rfl⟩⟩
  simpa using congrArg Finset.card he

/-- In a segmentation of `n > 0` positions, the probability that a uniform position is in block
`i` equals its length `P.blocksFun i` divided by `n`. -/
theorem segmentLaw_apply [NeZero n] (P : Composition n) (i : Fin P.length) :
    segmentLaw P i = (P.blocksFun i : ℝ≥0∞) / n := by
  rw [segmentLaw, fiber_mass]
  simp_rw [index_iff]
  rw [interval_count _ _ (P.sizeUpTo_le _), P.sizeUpTo_succ', Nat.add_sub_cancel_left]

/-- For `P` and `Q` on the same `n > 0` positions, the probability that one uniform position
lies in block `j` of `Q` and block `i` of `P` is their intersection length divided by `n`.
The length is the smaller right endpoint minus the larger left endpoint, truncated at zero. -/
theorem jointLaw_apply [NeZero n] (P Q : Composition n) (j : Fin Q.length) (i : Fin P.length) :
    jointLaw P Q (j, i) =
      ((min (Q.sizeUpTo (j.val + 1)) (P.sizeUpTo (i.val + 1)) -
        max (Q.sizeUpTo j) (P.sizeUpTo i) : ℕ) : ℝ≥0∞) / n := by
  rw [jointLaw, fiber_mass]
  simp_rw [Prod.mk.injEq, index_iff]
  have he (t : Fin n) : ((Q.sizeUpTo j ≤ t.val ∧ t.val < Q.sizeUpTo (j.val + 1)) ∧
      P.sizeUpTo i ≤ t.val ∧ t.val < P.sizeUpTo (i.val + 1)) ↔
      max (Q.sizeUpTo j) (P.sizeUpTo i) ≤ t.val ∧
        t.val < min (Q.sizeUpTo (j.val + 1)) (P.sizeUpTo (i.val + 1)) := by omega
  simp_rw [he]
  rw [interval_count _ _ ((min_le_left _ _).trans (Q.sizeUpTo_le _))]

/-- The first position of a block. -/
def start (P : Composition n) (i : Fin P.length) : Fin n :=
  P.embedding i ⟨0, P.one_le_blocksFun i⟩

private theorem index_start (P : Composition n) (i : Fin P.length) : P.index (start P i) = i :=
  P.index_embedding _ _

/-- The labels of the two parent blocks containing a union interval. -/
def cell (P Q : Composition n) (i : Fin (refinement P Q).length) : Fin Q.length × Fin P.length :=
  let t := start (refinement P Q) i
  (Q.index t, P.index t)

theorem cell_index (P Q : Composition n) (t : Fin n) :
    cell P Q ((refinement P Q).index t) = (Q.index t, P.index t) := by
  exact Prod.ext_iff.mpr ((refinement_index_eq_iff P Q _ _).mp (index_start _ _))

theorem cell_injective (P Q : Composition n) : Function.Injective (cell P Q) := by
  intro i k h
  have := (refinement_index_eq_iff P Q _ _).mpr (Prod.ext_iff.mp h)
  simpa only [index_start] using this

theorem joint_factor [NeZero n] (P Q : Composition n) :
    (segmentLaw (refinement P Q)).map (cell P Q) = jointLaw P Q := by
  rw [segmentLaw, PMF.map_comp, jointLaw]
  exact congrArg (fun f ↦ (PMF.uniformFintype (Fin n)).map f) (funext (cell_index P Q))

/-- For two segmentations of `n > 0` positions, the intervals between consecutive union
boundaries are in bijection with the positive-mass pairs of block labels of a single uniform
position. A pair with disjoint blocks does not belong to this support. -/
noncomputable def positiveCellEquiv [NeZero n] (P Q : Composition n) :
    Fin (refinement P Q).length ≃ (jointLaw P Q).support := by
  have hr : Set.range (cell P Q) = (jointLaw P Q).support := by
    rw [← joint_factor, PMF.support_map]
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i, (PMF.mem_support_iff _ _).mpr ?_, rfl⟩
      rw [segmentLaw_apply]
      simp [ENNReal.div_eq_zero_iff, Nat.ne_of_gt ((refinement P Q).one_le_blocksFun i)]
    · rintro ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
  rw [← hr]
  exact Equiv.ofInjective _ (cell_injective P Q)

private theorem entropy_embed {α β : Type*} [Fintype α] [Fintype β] (p : PMF α)
    (f : α → β) (hf : Function.Injective f) : shannonEntropy (p.map f) = shannonEntropy p := by
  classical
  unfold shannonEntropy
  congr 1
  symm
  apply Fintype.sum_of_injective f hf
  · intro b hb
    have h (a : α) : b ≠ f a := fun he ↦ hb ⟨a, he.symm⟩
    simp [PMF.map_apply, h]
  · intro a
    simp [PMF.map_apply, hf.eq_iff, tsum_fintype]

/-- Shannon entropy in bits of the block of `P` containing a position sampled uniformly from
its `n > 0` positions. -/
noncomputable def entropy [NeZero n] (P : Composition n) : ℝ := shannonEntropy (segmentLaw P)

/-- For `P` and `Q` on the same `n > 0` positions, sample one position uniformly. This is
the conditional entropy, in bits, of its `P` block given its `Q` block. -/
noncomputable def conditional [NeZero n] (P Q : Composition n) : ℝ :=
  finiteConditionalEntropy (jointLaw P Q)

/-- **Union formula** (Haiminen–Mannila–Terzi, Lemma 1). For segmentations `P` and `Q` of
`n > 0` positions, let `U` be the segmentation induced by the union of their boundaries. For
block labels taken at the same uniformly sampled position, `H(P | Q) = H(U) − H(Q)` in bits. -/
theorem conditional_eq_sub [NeZero n] (P Q : Composition n) :
    conditional P Q = entropy (refinement P Q) - entropy Q := by
  have h := shannonEntropy_eq_add_finiteConditionalEntropy (jointLaw P Q)
  have hj := entropy_embed (segmentLaw (refinement P Q)) _ (cell_injective P Q)
  rw [joint_factor] at hj
  have hm : (jointLaw P Q).map Prod.fst = segmentLaw Q := PMF.map_comp _ _ _
  rw [hm, hj] at h
  exact eq_sub_of_add_eq' h.symm

private theorem refinement_of_subset (P Q : Composition n) (h : P.boundaries ⊆ Q.boundaries) :
    refinement P Q = Q := boundaries_injective (by simpa using Finset.union_eq_right.mpr h)

/-- Let `P` and `Q` segment the same `n > 0` positions. If every boundary of `P` is a boundary
of `Q`, the `Q` block of a uniform position determines its `P` block, so `H(P | Q) = 0`. -/
theorem conditional_of_subset [NeZero n] (P Q : Composition n) (h : P.boundaries ⊆ Q.boundaries) :
    conditional P Q = 0 := by rw [conditional_eq_sub, refinement_of_subset P Q h, sub_self]

private theorem single_subset (P : Composition n) (hn : 0 < n) :
    (single n hn).boundaries ⊆ P.boundaries := by
  intro b hb
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hb
  have h : j = 0 ∨ j = Fin.last (single n hn).length := by
    have hj : j.val < 2 := j.isLt
    by_cases hz : j.val = 0
    · exact Or.inl (Fin.ext hz)
    · apply Or.inr
      apply Fin.ext
      change j.val = 1
      omega
  rcases h with rfl | rfl
  · exact ((single n hn).boundary_zero.symm ▸ P.toCompositionAsSet.zero_mem)
  · exact ((single n hn).boundary_last.symm ▸ P.toCompositionAsSet.getLast_mem)

private theorem ones_superset (P : Composition n) : P.boundaries ⊆ (ones n).boundaries := by
  have he : (ones n).boundaries = Finset.univ := Finset.eq_univ_of_card _ (by
    simp [(ones n).card_boundaries_eq_succ_length])
  simp [he]

/-- For a uniform position in a segmentation `P` of `n > 0` positions, its block-label entropy
in bits is the sum of `−(k/n) log₂(k/n)` over the block lengths `k`, counting each block once. -/
theorem entropy_eq_block_sum [NeZero n] (P : Composition n) : entropy P =
    (P.blocks.map fun k : ℕ ↦ Real.negMulLog ((k : ℝ) / n)).sum / Real.log 2 := by
  unfold entropy shannonEntropy
  simp only [segmentLaw_apply, ENNReal.toReal_div, ENNReal.toReal_natCast]
  rw [← P.ofFn_blocksFun, List.map_ofFn, List.sum_ofFn]
  rfl

/-- For `n > 0`, the block label of a uniform position in the single-block segmentation is
constant and has entropy zero. -/
theorem entropy_single [NeZero n] (hn : 0 < n) : entropy (single n hn) = 0 := by
  simp [entropy_eq_block_sum, (show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne')]

/-- For `n > 0`, segmenting all `n` positions into unit blocks gives a uniform position's block
label entropy `log₂ n` bits, the maximum over segmentations of those positions. -/
theorem entropy_ones [NeZero n] : entropy (ones n) = Real.logb 2 n := by
  have : Nonempty (Fin (ones n).length) := ⟨⟨0, by simp [NeZero.pos n]⟩⟩
  have h : segmentLaw (ones n) = PMF.uniformFintype (Fin (ones n).length) := by
    ext i
    simp [segmentLaw_apply]
  simpa [entropy] using (shannonEntropy_eq_logb_card_iff _).mpr h

/-- For a segmentation `P` of `n > 0` positions into `k` blocks, the entropy of the block
containing a uniform position satisfies `H(P) ≤ log₂ k ≤ log₂ n`. -/
theorem entropy_bounds [NeZero n] (P : Composition n) :
    entropy P ≤ Real.logb 2 P.length ∧ Real.logb 2 P.length ≤ Real.logb 2 n := by
  refine ⟨by simpa [entropy] using shannonEntropy_le_logb_card (segmentLaw P), ?_⟩
  exact Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast P.length_pos_of_pos (NeZero.pos n))
    (by exact_mod_cast P.length_le)

/-- Let `P` segment `n > 0` positions and let `S` be the single-block segmentation. Reading
both labels at one uniform position gives `H(P | S) = H(P)` and `H(S | P) = 0`. -/
theorem conditional_single [NeZero n] (P : Composition n) (hn : 0 < n) :
    conditional P (single n hn) = entropy P ∧ conditional (single n hn) P = 0 := by
  refine ⟨?_, conditional_of_subset _ _ (single_subset P hn)⟩
  rw [conditional_eq_sub, refinement_comm, refinement_of_subset _ _ (single_subset P hn),
    entropy_single, sub_zero]

/-- Let `P` segment `n > 0` positions and let `I` be the segmentation into unit blocks.
Reading both labels at one uniform position gives `H(P | I) = 0` and `H(I | P) = log₂ n − H(P)`. -/
theorem conditional_ones [NeZero n] (P : Composition n) :
    conditional P (ones n) = 0 ∧ conditional (ones n) P = Real.logb 2 n - entropy P := by
  refine ⟨conditional_of_subset _ _ (ones_superset P), ?_⟩
  rw [conditional_eq_sub, refinement_comm, refinement_of_subset _ _ (ones_superset P), entropy_ones]

/-- For two segmentations `P` and `Q` of `n > 0` positions, their entropy distance in bits is
`H(P | Q) + H(Q | P)`, using both block labels of the same uniform position. -/
noncomputable def distance [NeZero n] (P Q : Composition n) : ℝ := conditional P Q + conditional Q P

/-- Let `P` and `Q` segment the same `n > 0` positions, and let `U` segment them at the union
of their boundaries. For the block labels of one uniform position, the entropy distance is
`2 H(U) − H(P) − H(Q)` bits. -/
theorem distance_eq [NeZero n] (P Q : Composition n) :
    distance P Q = 2 * entropy (refinement P Q) - entropy P - entropy Q := by
  rw [distance, conditional_eq_sub, conditional_eq_sub, refinement_comm Q P]
  ring

theorem distance_comm [NeZero n] (P Q : Composition n) : distance P Q = distance Q P := add_comm _ _

private theorem cond_nonneg {α β : Type*} [Fintype α] [Fintype β] (p : PMF (α × β)) :
    0 ≤ finiteConditionalEntropy p := by
  unfold finiteConditionalEntropy
  rw [neg_nonneg]
  apply Finset.sum_nonpos
  intro a _
  apply Finset.sum_nonpos
  intro b _
  have h : (p (a, b)).toReal ≤ ((p.map Prod.fst) a).toReal := by
    rw [PMF.toReal_map_fst_apply]
    exact Finset.single_le_sum (f := fun i ↦ (p (a, i)).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ b)
  exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
    (Real.logb_nonpos one_lt_two (by positivity) (div_le_one_of_le₀ h ENNReal.toReal_nonneg))

/-- Read both segmentation labels at one uniform position among `n > 0` positions. If their
entropy distance is at most `ε`, then `H(P | Q) ≤ ε` and `H(Q | P) ≤ ε`. -/
theorem conditional_le_of_distance_le [NeZero n] (P Q : Composition n) {ε : ℝ}
    (h : distance P Q ≤ ε) : conditional P Q ≤ ε ∧ conditional Q P ≤ ε := by
  have hp : 0 ≤ conditional P Q := cond_nonneg _
  have hq : 0 ≤ conditional Q P := cond_nonneg _
  unfold distance at h
  constructor <;> linarith

/-! ### A comparison-counted merge of the right endpoints -/

/-- Starting at `s`, add each natural length to the running total and emit the new total.
No separate starting element is prepended. A zero length repeats the current total;
positive lengths give strictly increasing right endpoints. -/
def endsFrom (s : ℕ) : List ℕ → List ℕ
  | [] => []
  | k :: ks => (s + k) :: endsFrom (s + k) ks

private theorem length_endsFrom (s : ℕ) (ks : List ℕ) : (endsFrom s ks).length = ks.length := by
  induction ks generalizing s <;> simp [endsFrom, *]

private theorem get_endsFrom (s : ℕ) (ks : List ℕ) (i : ℕ) (h : i < (endsFrom s ks).length) :
    (endsFrom s ks)[i] = s + (ks.take (i + 1)).sum := by
  induction ks generalizing s i with
  | nil => simp [endsFrom] at h
  | cons k ks ih => cases i <;> simp [endsFrom, ih, Nat.add_assoc]

private theorem ends_eq (P : Composition n) : endsFrom 0 P.blocks =
    List.ofFn (fun i : Fin P.length ↦ (P.boundary i.succ).val) := by
  apply List.ext_getElem
  · simp [length_endsFrom]
  · intro i hi hj
    simp only [get_endsFrom, Nat.zero_add, List.getElem_ofFn]
    rfl

private theorem ends_sorted (P : Composition n) : (endsFrom 0 P.blocks).Pairwise (· < ·) := by
  rw [← List.sortedLT_iff_pairwise, ends_eq, List.sortedLT_ofFn_iff]
  exact fun _ _ h ↦ P.boundary.strictMono (Fin.succ_lt_succ_iff.mpr h)

private theorem mem_ends (P : Composition n) (x : ℕ) : x ∈ endsFrom 0 P.blocks ↔
    ∃ b ∈ P.boundaries, b.val = x ∧ 0 < x := by
  rw [ends_eq, List.mem_ofFn']
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨_, Finset.mem_map.mpr ⟨i.succ, Finset.mem_univ _, rfl⟩, rfl, ?_⟩
    have h := P.boundary.strictMono (Fin.succ_pos i)
    change (0 : Fin (n + 1)) < P.boundary i.succ
    simpa only [P.boundary_zero] using h
  · rintro ⟨b, hb, rfl, hx⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hb
    change 0 < (P.boundary j).val at hx
    by_cases h : j = 0
    · simp [h] at hx
    · exact ⟨j.pred h, congrArg Fin.val (congrArg P.boundary (Fin.succ_pred j h))⟩

/-- Starting with previous endpoint `s`, return each endpoint minus the previous one in list
order, using natural subtraction. A decrease gives zero; increasing endpoints give block lengths. -/
def gapsFrom (s : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x - s) :: gapsFrom x xs

private theorem gaps_ends (s : ℕ) (ks : List ℕ) : gapsFrom s (endsFrom s ks) = ks := by
  induction ks generalizing s <;> simp [endsFrom, gapsFrom, *]

/-- Outputs of the scan. `comparisons` counts three-way comparisons and `advances` counts
consumed input endpoints, including two advances for a tie. -/
structure Scan where
  ends : List ℕ
  comparisons : ℕ
  advances : ℕ
  deriving DecidableEq, Repr

/-- Record one comparison, the emitted endpoint and the number of cursors advanced there. -/
def Scan.emit (x count : ℕ) (r : Scan) : Scan :=
  ⟨x :: r.ends, r.comparisons + 1, r.advances + count⟩

/-- Merge sorted positive right-end lists, stopping when either input is exhausted. For two
segmentations both inputs finish at the same terminal cut, so nothing is discarded. -/
def merge : List ℕ → List ℕ → Scan
  | [], _ | _, [] => ⟨[], 0, 0⟩
  | x :: xs, y :: ys =>
    match compare x y with
    | .lt => (merge xs (y :: ys)).emit x 1
    | .eq => (merge xs ys).emit x 2
    | .gt => (merge (x :: xs) ys).emit y 1
  termination_by xs ys => xs.length + ys.length

private theorem merge_comparisons (xs ys : List ℕ) :
    (merge xs ys).comparisons = (merge xs ys).ends.length := by
  fun_induction merge <;> simp_all [Scan.emit]

private theorem ends_terminal (P : Composition n) (hn : 0 < n) : n ∈ endsFrom 0 P.blocks :=
  (mem_ends P n).mpr ⟨Fin.last n, P.toCompositionAsSet.getLast_mem, rfl, hn⟩

private theorem ends_bounded (P : Composition n) {x : ℕ}
    (hx : x ∈ endsFrom 0 P.blocks) : x ≤ n := by
  obtain ⟨b, _, rfl, _⟩ := (mem_ends P x).mp hx
  exact Nat.lt_succ_iff.mp b.isLt

private def Cofinal (xs ys : List ℕ) : Prop :=
  (∀ x ∈ xs, ∃ y ∈ ys, x ≤ y) ∧ (∀ y ∈ ys, ∃ x ∈ xs, y ≤ x)

private theorem merge_spec (xs ys : List ℕ) (hs : xs.Pairwise (· < ·)) (ht : ys.Pairwise (· < ·))
    (hc : Cofinal xs ys) : (merge xs ys).ends.Pairwise (· < ·) ∧
      (∀ v, v ∈ (merge xs ys).ends ↔ v ∈ xs ∨ v ∈ ys) ∧
        (merge xs ys).advances = xs.length + ys.length := by
  fun_induction merge with
  | case1 ys =>
    have he : ys = [] := by cases ys <;> simp_all [Cofinal]; grind
    simp [he]
  | case2 xs _ =>
    have he : xs = [] := by cases xs <;> simp_all [Cofinal]; grind
    simp [he]
  | case3 x xs y ys h ih =>
    have hxy := compare_lt_iff_lt.mp h
    have htail : Cofinal xs (y :: ys) := by
      rcases hc with ⟨hl, hr⟩
      refine ⟨fun v hv ↦ hl v (List.mem_cons_of_mem _ hv), ?_⟩
      intro v hv
      obtain ⟨w, hw, hvw⟩ := hr v hv
      refine ⟨w, ?_, hvw⟩
      grind [List.pairwise_cons]
    obtain ⟨a, b, c⟩ := ih (List.pairwise_cons.mp hs).2 ht htail
    simp only [Scan.emit, List.pairwise_cons, List.mem_cons, List.length_cons] at *
    grind
  | case4 x xs y ys h ih =>
    have hxy := compare_eq_iff_eq.mp h
    subst y
    have drop (as bs : List ℕ) (ha : (x :: as).Pairwise (· < ·))
        (hab : ∀ v ∈ x :: as, ∃ w ∈ x :: bs, v ≤ w) : ∀ v ∈ as, ∃ w ∈ bs, v ≤ w := by
      intro v hv
      obtain ⟨w, hw, hvw⟩ := hab v (List.mem_cons_of_mem _ hv)
      exact ⟨w, by grind [List.pairwise_cons], hvw⟩
    obtain ⟨a, b, c⟩ := ih (List.pairwise_cons.mp hs).2 (List.pairwise_cons.mp ht).2
      ⟨drop xs ys hs hc.1, drop ys xs ht hc.2⟩
    simp only [Scan.emit, List.pairwise_cons, List.mem_cons, List.length_cons] at *
    grind
  | case5 x xs y ys h ih =>
    have hyx := compare_gt_iff_gt.mp h
    have htail : Cofinal (x :: xs) ys := by
      rcases hc with ⟨hl, hr⟩
      refine ⟨?_, fun v hv ↦ hr v (List.mem_cons_of_mem _ hv)⟩
      intro v hv
      obtain ⟨w, hw, hvw⟩ := hl v hv
      refine ⟨w, ?_, hvw⟩
      grind [List.pairwise_cons]
    obtain ⟨a, b, c⟩ := ih hs (List.pairwise_cons.mp ht).2 htail
    simp only [Scan.emit, List.pairwise_cons, List.mem_cons, List.length_cons] at *
    grind

/-- Scan both compositions' right endpoints, formed by running sums of the block lengths. -/
def scan (P Q : Composition n) : Scan := merge (endsFrom 0 P.blocks) (endsFrom 0 Q.blocks)

private theorem scan_correct (P Q : Composition n) (hn : 0 < n) :
    (scan P Q).ends = endsFrom 0 (refinement P Q).blocks ∧
      (scan P Q).advances = P.length + Q.length := by
  obtain ⟨hs, hm, ha⟩ := merge_spec _ _ (ends_sorted P) (ends_sorted Q)
    ⟨fun _ hx ↦ ⟨n, ends_terminal Q hn, ends_bounded P hx⟩,
      fun _ hy ↦ ⟨n, ends_terminal P hn, ends_bounded Q hy⟩⟩
  refine ⟨hs.eq_of_mem_iff (ends_sorted _) (fun x ↦ ?_), by simpa [length_endsFrom, scan] using ha⟩
  rw [hm, mem_ends, mem_ends, mem_ends, refinement_boundaries]
  simp only [Finset.mem_union]
  grind

/-- For segmentations `P` and `Q` of `n > 0` positions, the gaps from zero through the scanned
right endpoints are, in order, the block lengths induced by the union of their boundaries. -/
theorem scan_gaps (P Q : Composition n) (hn : 0 < n) :
    gapsFrom 0 (scan P Q).ends = (refinement P Q).blocks := by
  rw [(scan_correct P Q hn).1, gaps_ends]

/-- A scan on a nonempty sequence makes one three-way comparison per union block and advances
once per input block. The final shared endpoint saves at least one comparison; zero is not read. -/
theorem scan_cost (P Q : Composition n) (hn : 0 < n) :
    (scan P Q).comparisons = (refinement P Q).length ∧ (scan P Q).advances = P.length + Q.length ∧
      (refinement P Q).length ≤ P.length + Q.length - 1 := by
  obtain ⟨he, ha⟩ := scan_correct P Q hn
  refine ⟨(merge_comparisons _ _).trans ((congrArg List.length he).trans (length_endsFrom _ _)),
    ha, ?_⟩
  have htwo : 1 < (P.boundaries ∩ Q.boundaries).card := by
    apply Finset.one_lt_card.mpr
    refine ⟨0, Finset.mem_inter.mpr ⟨P.toCompositionAsSet.zero_mem, Q.toCompositionAsSet.zero_mem⟩,
      Fin.last n, Finset.mem_inter.mpr ⟨P.toCompositionAsSet.getLast_mem,
        Q.toCompositionAsSet.getLast_mem⟩, ?_⟩
    exact fun h ↦ hn.ne (congrArg Fin.val h)
  have hc := Finset.card_union_add_card_inter P.boundaries Q.boundaries
  rw [← refinement_boundaries, card_boundaries_eq_succ_length, card_boundaries_eq_succ_length,
    card_boundaries_eq_succ_length] at hc
  omega

/-- For any natural `n` and list of natural lengths, sum `−x ln x` for `x = k/n` over the
entries `k`, and return that sum paired with the entry count. Division is real and totalized
at zero; a zero weight contributes zero. When `n > 0` and the lengths sum to `n`, the weights
are probabilities and dividing the sum by `ln 2` gives their Shannon entropy in bits. -/
noncomputable def weightedPass (n : ℕ) : List ℕ → ℝ × ℕ
  | [] => (0, 0)
  | k :: ks =>
    let r := weightedPass n ks
    (Real.negMulLog ((k : ℝ) / n) + r.1, r.2 + 1)

private theorem weighted_spec (n : ℕ) (ks : List ℕ) : weightedPass n ks =
    ((ks.map fun k : ℕ ↦ Real.negMulLog ((k : ℝ) / n)).sum, ks.length) := by
  induction ks <;> simp [weightedPass, *]

/-- Apply `weightedPass` to the scanned gaps and to the block lengths of `P` and `Q`. From
the gap sum subtract each input sum, `Q` first and then `P`, and divide by `ln 2`. Return
these two values and the total entry count of the three passes. For `n > 0` the values are
`H(P | Q)` and `H(Q | P)` for block labels at one uniform position. For `n = 0` the arithmetic
result is `((0, 0), 0)`; there is no uniform-position law. The count measures `negMulLog`
contributions, not logarithm runtime or bit complexity. -/
noncomputable def evaluate (P Q : Composition n) : (ℝ × ℝ) × ℕ :=
  let u := weightedPass n (gapsFrom 0 (scan P Q).ends)
  let p := weightedPass n P.blocks
  let q := weightedPass n Q.blocks
  (((u.1 - q.1) / Real.log 2, (u.1 - p.1) / Real.log 2), u.2 + p.2 + q.2)

/-- For `P` and `Q` on the same `n > 0` positions, the boundary algorithm returns
`(H(P | Q), H(Q | P))` in bits for the two block labels of one uniform position. Its count is
`kU + kP + kQ`: one `negMulLog` term per block in the union refinement and the two inputs. -/
theorem evaluate_correct [NeZero n] (P Q : Composition n) : evaluate P Q =
    ((conditional P Q, conditional Q P), (refinement P Q).length + P.length + Q.length) := by
  rw [evaluate, scan_gaps _ _ (NeZero.pos n), conditional_eq_sub, conditional_eq_sub,
    refinement_comm Q P]
  simp only [weighted_spec, entropy_eq_block_sum, sub_div]

end Segmentation
end Composition
