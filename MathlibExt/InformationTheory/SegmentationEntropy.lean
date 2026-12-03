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

theorem map_cell_segmentLaw_refinement [NeZero n] (P Q : Composition n) :
    (segmentLaw (refinement P Q)).map (cell P Q) = jointLaw P Q := by
  rw [segmentLaw, PMF.map_comp, jointLaw]
  exact congrArg (fun f ↦ (PMF.uniformFintype (Fin n)).map f) (funext (cell_index P Q))

/-- For two segmentations of the same nonempty sequence, the block-label pairs obtained from
union intervals are exactly the support of the joint law of one uniform position. -/
theorem range_cell [NeZero n] (P Q : Composition n) :
    Set.range (cell P Q) = (jointLaw P Q).support := by
  rw [← map_cell_segmentLaw_refinement, PMF.support_map]
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨i, (PMF.mem_support_iff _ _).mpr ?_, rfl⟩
    rw [segmentLaw_apply]
    simp [ENNReal.div_eq_zero_iff, Nat.ne_of_gt ((refinement P Q).one_le_blocksFun i)]
  · rintro ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩

/-- For two segmentations of `n > 0` positions, the intervals between consecutive union
boundaries are in bijection with the positive-mass pairs of block labels of a single uniform
position. A pair with disjoint blocks does not belong to this support. -/
noncomputable def positiveCellEquiv [NeZero n] (P Q : Composition n) :
    Fin (refinement P Q).length ≃ (jointLaw P Q).support :=
  (Equiv.ofInjective (cell P Q) (cell_injective P Q)).trans (Set.equivOfEq (range_cell P Q))

/-- For two segmentations of the same nonempty sequence, the positive-cell bijection sends each
union interval to the pair of its `Q` and `P` block labels, in that order. -/
@[simp] theorem positiveCellEquiv_apply [NeZero n] (P Q : Composition n)
    (i : Fin (refinement P Q).length) : (positiveCellEquiv P Q i).val = cell P Q i := rfl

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
  have hj := shannonEntropy_map_of_injective (segmentLaw (refinement P Q)) _ (cell_injective P Q)
  rw [map_cell_segmentLaw_refinement] at hj
  have hm : (jointLaw P Q).map Prod.fst = segmentLaw Q := PMF.map_comp _ _ _
  rw [hm, hj] at h
  exact eq_sub_of_add_eq' h.symm

private theorem refinement_of_subset (P Q : Composition n) (h : P.boundaries ⊆ Q.boundaries) :
    refinement P Q = Q := boundaries_injective (by simpa using Finset.union_eq_right.mpr h)

/-- Let `P` and `Q` segment the same `n > 0` positions. If every boundary of `P` is a boundary
of `Q`, the `Q` block of a uniform position determines its `P` block, so `H(P | Q) = 0`. -/
theorem conditional_eq_zero_of_subset [NeZero n] (P Q : Composition n)
    (h : P.boundaries ⊆ Q.boundaries) :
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
theorem entropy_single [NeZero n] : entropy (single n (NeZero.pos n)) = 0 := by
  simp [entropy_eq_block_sum, (show (n : ℝ) ≠ 0 by exact_mod_cast (NeZero.pos n).ne')]

/-- For `n > 0`, segmenting all `n` positions into unit blocks gives a uniform position's block
label entropy `log₂ n` bits. This attains the upper bound in `entropy_bounds`. -/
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
theorem conditional_single [NeZero n] (P : Composition n) :
    conditional P (single n (NeZero.pos n)) = entropy P ∧
      conditional (single n (NeZero.pos n)) P = 0 := by
  refine ⟨?_, conditional_eq_zero_of_subset _ _ (single_subset P (NeZero.pos n))⟩
  rw [conditional_eq_sub, refinement_comm,
    refinement_of_subset _ _ (single_subset P (NeZero.pos n)), entropy_single, sub_zero]

/-- Let `P` segment `n > 0` positions and let `I` be the segmentation into unit blocks.
Reading both labels at one uniform position gives `H(P | I) = 0` and `H(I | P) = log₂ n − H(P)`. -/
theorem conditional_ones [NeZero n] (P : Composition n) :
    conditional P (ones n) = 0 ∧ conditional (ones n) P = Real.logb 2 n - entropy P := by
  refine ⟨conditional_eq_zero_of_subset _ _ (ones_superset P), ?_⟩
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

/-- Read both segmentation labels at one uniform position among `n > 0` positions. If their
entropy distance is at most `ε`, then `H(P | Q) ≤ ε` and `H(Q | P) ≤ ε`. -/
theorem conditional_le_of_distance_le [NeZero n] (P Q : Composition n) {ε : ℝ}
    (h : distance P Q ≤ ε) : conditional P Q ≤ ε ∧ conditional Q P ≤ ε := by
  have hp : 0 ≤ conditional P Q := finiteConditionalEntropy_nonneg _
  have hq : 0 ≤ conditional Q P := finiteConditionalEntropy_nonneg _
  unfold distance at h
  constructor <;> linarith

end Segmentation
end Composition
