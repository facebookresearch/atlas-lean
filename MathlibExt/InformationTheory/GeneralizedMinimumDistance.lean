/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import MathlibExt.Probability.ProbabilityMassFunction.Expectation

/-!
# Generalized minimum-distance decoding of concatenated codes

Reference: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
§14.3, Lemmas 14.3.1–14.3.2, Algorithms 14.3.1–14.3.3, pp. 293–297.
-/

public section

namespace InformationTheory.GMD
open Finset
variable {ι A F : Type*} {n d D : ℕ}

/-- **GMD erasure threshold.** For a received inner block and its tentative decoded symbol,
let $t_i=\min(2\Delta_i,d)$, where $\Delta_i$ is the distance from the received block to the
tentative codeword. The erasure probability is $t_i/d$ for $d>0$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version dated August 26, 2025, §14.3, Algorithm 14.3.1, steps 2–4. The algorithm caps the
block distance at $d/2$ to obtain its weight $w_i$; this definition uses the integer
threshold $t_i=2w_i$. -/
@[expose] def threshold [DecidableEq F] (d : ℕ) (encI : A → Fin n → F) (received : ι → Fin n → F)
    (tentative : ι → A) (i : ι) := min (2 * hammingDist (encI (tentative i)) (received i)) d

/-- **Threshold erasure word.** Given integer thresholds $t_i$ and a trial $0\le k<d$, erase
position $i$ if $k<t_i$ and otherwise retain its tentative symbol.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, §14.3, Algorithm 14.3.2 (the trial at $\theta=k/d$). -/
@[expose] def thresholdWord (t : ι → ℕ) (tentative : ι → A) (k : Fin d) (i : ι) : Option A :=
  if k.val < t i then none else some (tentative i)

/-- Erasures cost one; an unerased wrong symbol costs two. -/
private def blockCost [DecidableEq A] (a : A) : Option A → ℕ
  | none => 1
  | some b => if b = a then 0 else 2

/-- **Weighted outer decoding cost.** Given a transmitted outer word and a tentative word
with erasures, count each unerased erroneous symbol twice and each erased symbol once, giving
$2e+s$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, §14.3, Lemma 14.3.1. -/
@[expose] def weightedCost [Fintype ι] [DecidableEq A] (truth : ι → A) (w : ι → Option A) : ℕ :=
  2 * #{i | w i ≠ none ∧ w i ≠ some (truth i)} + #{i | w i = none}

variable [DecidableEq A]

private lemma weightedCost_eq_sum [Fintype ι] (truth : ι → A) (w : ι → Option A) :
    weightedCost truth w = ∑ i, blockCost (truth i) (w i) := by
  simp only [weightedCost, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  cases h : w i with
  | none => simp [blockCost]
  | some b => by_cases hb : b = truth i <;> simp [blockCost, hb]

/-- There are precisely `t` erasing thresholds and `d-t` keeping thresholds. -/
private lemma sum_threshold_block (a b : A) (t : ℕ) (ht : t ≤ d) :
    (∑ k : Fin d, blockCost a (if k.val < t then none else some b)) =
      t + (d - t) * blockCost a (some b) := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ blockCost a (if k < t then none else some b))]
  conv_lhs => rw [← Nat.add_sub_of_le ht, sum_range_add]
  have h : (∑ k ∈ range t, blockCost a (if k < t then none else some b)) = t := by
    calc
      _ = ∑ _ ∈ range t, 1 := sum_congr rfl fun k hk ↦ by simp [mem_range.mp hk, blockCost]
      _ = _ := by simp
  simp [h, Nat.not_lt.mpr (Nat.le_add_right _ _)]

variable [DecidableEq F] (encI : A → Fin n → F) (received : ι → Fin n → F) (truth tentative : ι → A)
local notation "t" => threshold d encI received tentative
local notation "w" => thresholdWord (d := d) t tentative
local notation "c" => fun i ↦ hammingDist (encI (truth i)) (received i)

/-- The per-coordinate weighted cost summed over thresholds is bounded by twice the
actual block errors. If the tentative symbol is wrong, separation and the triangle
inequality give `d ≤ tentativeDistance + trueDistance`. -/
private lemma block_budget (i : ι) (hsep : ∀ a b, a ≠ b → d ≤ hammingDist (encI a) (encI b))
    (hML : ∀ i a, hammingDist (encI (tentative i)) (received i) ≤
      hammingDist (encI a) (received i)) :
    t i + (d - t i) * blockCost (truth i) (some (tentative i)) ≤ 2 * c i := by
  by_cases he : tentative i = truth i
  · simp [threshold, he, blockCost]
  · have h := (hsep _ _ he).trans (hammingDist_triangle_right _ _ (received i))
    have hm := hML i (truth i)
    simp [threshold, blockCost, he]; omega

variable [Fintype ι]

/-- Exact cost identity for the common-threshold family, prior to averaging. -/
private lemma sum_weightedCost_eq : (∑ k : Fin d, weightedCost truth (w k)) =
    ∑ i, (t i + (d - t i) * blockCost (truth i) (some (tentative i))) := by
  simp_rw [weightedCost_eq_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_threshold_block _ _ _ (min_le_right ..)

variable (hsep : ∀ a b, a ≠ b → d ≤ hammingDist (encI a) (encI b))
    (hML : ∀ i a, hammingDist (encI (tentative i)) (received i) ≤
      hammingDist (encI a) (received i))
include hsep hML

private lemma sum_weightedCost_le : (∑ k : Fin d, weightedCost truth (w k)) ≤ 2 * ∑ i, c i := by
  rw [sum_weightedCost_eq, mul_sum]
  exact sum_le_sum fun i _ ↦ block_budget encI received truth tentative i hsep hML

/-- The expectation over a single uniform threshold is the arithmetic average of the
`d` deterministic costs. Its numerator is bounded by twice the number of channel errors. -/
private theorem expected_weightedCost_le [NeZero d] :
    (PMF.uniformFintype (Fin d)).expect (fun k ↦ (weightedCost truth (w k) : ℝ)) ≤
      (2 * (∑ i, c i) : ℕ) / (d : ℝ) := by
  rw [PMF.expect_uniformOfFintype, Fintype.card_fin, ← Nat.cast_sum, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast sum_weightedCost_le encI received truth tentative hsep hML)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Below half the product distance, at least one of the `d` deterministic erasure
patterns satisfies the outer error/erasure decoding criterion. -/
private theorem exists_good_threshold (hr : 2 * ∑ i, c i < D * d) :
    ∃ k : Fin d, weightedCost truth (w k) < D := by
  by_contra! h
  have hl : (∑ _ : Fin d, D) ≤ ∑ k : Fin d, weightedCost truth (w k) := sum_le_sum fun k _ ↦ h k
  simp only [sum_const, card_fin, smul_eq_mul] at hl
  have hu := sum_weightedCost_le encI received truth tentative hsep hML
  rw [Nat.mul_comm D d] at hr
  exact (not_lt_of_ge (hl.trans hu)) hr

omit hsep hML
variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Only the erasure marginals matter to the expected cost: an arbitrary joint law
on masks gives the same answer as independent erasures with the same probabilities. -/
private lemma expected_cost_of_marginals (law : PMF Ω) (erase : Ω → ι → Bool) (r : ι → ℝ)
    (hm : ∀ i, (∑ z with erase z i, (law z).toReal) = r i) :
    law.expect (fun z ↦
      (weightedCost truth (fun i ↦ if erase z i then none else some (tentative i)) : ℝ)) =
      ∑ i, (r i + (1 - r i) * blockCost (truth i) (some (tentative i))) := by
  have hmass : ∑ z, (law z).toReal = 1 := by simpa [PMF.expect_eq_sum] using law.expect_const 1
  simp_rw [weightedCost_eq_sum, Nat.cast_sum]
  rw [PMF.expect_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  let b : ℝ := blockCost (truth i) (some (tentative i))
  rw [PMF.expect_eq_sum]
  calc
    _ = ∑ z, ((law z).toReal * b + (if erase z i then (law z).toReal else 0) * (1 - b)) := by
      refine sum_congr rfl fun z _ ↦ ?_
      cases erase z i <;> by_cases hi : tentative i = truth i <;> simp [blockCost, b, hi]
      ring
    _ = b + r i * (1 - b) := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, hmass, one_mul, ← sum_filter, hm]
    _ = _ := by dsimp [b]; ring

/-- A finite mask law with the threshold erasure marginals has exactly the expected
cost of the common-threshold decoder, irrespective of correlations. -/
private theorem expected_cost_eq_uniform [NeZero d] (law : PMF Ω) (erase : Ω → ι → Bool)
    (hm : ∀ i, (∑ z with erase z i, (law z).toReal) = (t i : ℝ) / d) :
    law.expect (fun z ↦
      (weightedCost truth (fun i ↦ if erase z i then none else some (tentative i)) : ℝ)) =
      (PMF.uniformFintype (Fin d)).expect (fun k ↦ (weightedCost truth (w k) : ℝ)) := by
  rw [expected_cost_of_marginals truth tentative law erase _ hm, PMF.expect_uniformOfFintype,
    Fintype.card_fin, ← Nat.cast_sum, sum_weightedCost_eq, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have ht : t i ≤ d := min_le_right ..
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub ht]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  field_simp [hd]

end InformationTheory.GMD

namespace InformationTheory.GMD
open Finset
variable {ι A F : Type*} {n d D : ℕ} [Fintype ι] [DecidableEq ι] [NeZero d]

private lemma uniform_vector_eval (i : ι) (f : Fin d → ℝ) :
    (PMF.uniformFintype (ι → Fin d)).expect (fun K ↦ f (K i)) =
      (PMF.uniformFintype (Fin d)).expect f := by
  let B := {j : ι // j ≠ i} → Fin d
  let e : (ι → Fin d) ≃ Fin d × B := Equiv.piSplitAt i (fun _ ↦ Fin d)
  have hc : Fintype.card (ι → Fin d) = d * Fintype.card B := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
  have hsum := e.sum_comp (fun z : Fin d × B ↦ f z.1)
  change ∑ K : ι → Fin d, f (K i) = _ at hsum
  rw [Fintype.sum_prod_type] at hsum
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hsum
  rw [PMF.expect_uniformOfFintype, PMF.expect_uniformOfFintype, hc, Nat.cast_mul,
    Fintype.card_fin, hsum]
  have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- Erasure at a fixed coordinate has probability `s/d`, proved for the actual joint sampler. -/
private lemma uniform_vector_erasure_mass (i : ι) (s : ℕ) (hs : s ≤ d) :
    (∑ K : ι → Fin d with (K i).val < s, (PMF.uniformFintype (ι → Fin d) K).toReal) =
      (s : ℝ) / d := by
  classical
  let f (k : Fin d) : ℝ := if k.val < s then 1 else 0
  have h := uniform_vector_eval i f
  have hcr : ∑ k, f k = (s : ℝ) := by
    change (∑ k : Fin d, if k.val < s then (1 : ℝ) else 0) = _
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < s then (1 : ℝ) else 0), sum_boole]
    have hset : {k ∈ range d | k < s} = range s := by
      ext k; simp only [mem_filter, mem_range]; omega
    rw [hset, card_range]
  rw [PMF.expect_uniformOfFintype f, Fintype.card_fin, hcr] at h
  rw [div_eq_inv_mul, ← h, PMF.expect_eq_sum, sum_filter]
  exact sum_congr rfl fun K _ ↦ by by_cases hK : (K i).val < s <;> simp [f, hK]

variable [DecidableEq A] [DecidableEq F] (encI : A → Fin n → F) (received : ι → Fin n → F)
    (truth tentative : ι → A)
local notation "t" => threshold d encI received tentative

/-- The randomized decoder uses independent coordinate thresholds. Its expected outer
decoding cost equals that obtained with a single common threshold. -/
private theorem independent_expected_cost_eq_uniform :
    (PMF.uniformFintype (ι → Fin d)).expect (fun K ↦ (weightedCost truth
      (fun i ↦ thresholdWord t tentative (K i) i) : ℝ)) =
    (PMF.uniformFintype (Fin d)).expect
        (fun k ↦ (weightedCost truth (thresholdWord t tentative k) : ℝ)) := by
  let erase (K : ι → Fin d) (i : ι) := decide ((K i).val < t i)
  have h (i : ι) := uniform_vector_erasure_mass i (t i) (d := d) (min_le_right ..)
  simpa only [erase, decide_eq_true_eq, thresholdWord] using
    expected_cost_eq_uniform encI received truth tentative (PMF.uniformFintype (ι → Fin d)) erase
      (fun i ↦ by simpa only [erase, decide_eq_true_eq] using h i)

/-- **Expected error-and-erasure cost of randomized GMD.** Suppose the inner code has distance
at least $d>0$ and each tentative symbol minimizes the received block's Hamming distance.
Here position $i$ is erased with probability $t_i/d$ by drawing a uniform integer threshold
independently at each position. If the total number of physical
errors is strictly less than $Dd/2$, then the expected cost $2e+s$ is strictly less than
$D$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, §14.3.1, Algorithm 14.3.1 and Lemma 14.3.1, pp. 293–295.
For a received word within $Dd/2$ (strictly) of a transmitted concatenated codeword, the
book proves the independent-erasure bound $\mathbb E[2e+s]<D$. Here the independent
integer thresholds realize those erasure probabilities exactly; the proof needs only finite
positions, an arbitrary reference outer word, inner separation and supplied nearest symbols,
not membership in an outer code. -/
theorem independent_expected_cost_lt
    (hsep : ∀ a b, a ≠ b → d ≤ hammingDist (encI a) (encI b))
    (hML : ∀ i a, hammingDist (encI (tentative i)) (received i) ≤
      hammingDist (encI a) (received i))
    (hr : 2 * ∑ i, hammingDist (encI (truth i)) (received i) < D * d) :
    (PMF.uniformFintype (ι → Fin d)).expect (fun K ↦ (weightedCost truth
      (fun i ↦ thresholdWord t tentative (K i) i) : ℝ)) < D := by
  rw [independent_expected_cost_eq_uniform]
  refine (expected_weightedCost_le encI received truth tentative hsep hML).trans_lt ?_
  apply (div_lt_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d)))).2
  exact_mod_cast hr

end InformationTheory.GMD

namespace InformationTheory.GMD
open Finset

variable {M A F : Type*} {N n d D : ℕ} [DecidableEq A] [DecidableEq F]

/-- **Concatenated-word distance.** Count physical symbol discrepancies between the inner
encodings of a transmitted outer word and the received blocks, summing the block Hamming
distances.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, §14.3, (14.2). -/
@[expose] def physicalDistance (encI : A → Fin n → F) (outer : Fin N → A)
    (received : Fin N → Fin n → F) : ℕ := ∑ i, hammingDist (encI (outer i)) (received i)

private lemma separated (encO : M → Fin N → A) (encI : A → Fin n → F)
    (hO : ∀ a b, a ≠ b → D ≤ hammingDist (encO a) (encO b))
    (hI : ∀ a b, a ≠ b → d ≤ hammingDist (encI a) (encI b)) {a b : M} (hne : a ≠ b)
    (y : Fin N → Fin n → F) :
    D * d ≤ physicalDistance encI (encO a) y + physicalDistance encI (encO b) y := by
  calc D * d ≤ hammingDist (encO a) (encO b) * d := Nat.mul_le_mul_right _ (hO _ _ hne)
       _ ≤ _ := by
         rw [hammingDist, card_filter, sum_mul, physicalDistance, physicalDistance,
           ← sum_add_distrib]
         refine sum_le_sum fun i _ ↦ ?_
         split_ifs with h
         · simpa using (hI _ _ h).trans (hammingDist_triangle_right _ _ (y i))
         · simp

/-- **GMD trial thresholds.** The deterministic decoder tests the two endpoints $0,d$
and each distinct clipped block threshold $t_i$, in integer units.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, §14.3.3, Algorithm 14.3.3, step 4 (after scaling by $d$). -/
@[expose] def breakpoints (d : ℕ) (t : Fin N → ℕ) : Finset ℕ := insert 0 (insert d (univ.image t))

omit [DecidableEq A] in
/-- **Number of GMD threshold trials.** For clipped thresholds $t_i=\min(2\Delta_i,d)$ there
are at most $\lfloor d/2\rfloor+2$ trials, including both endpoints.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, §14.3.3, the discretization immediately before Algorithm
14.3.3. -/
theorem card_breakpoints_le (encI : A → Fin n → F) (y : Fin N → Fin n → F) (a : Fin N → A) :
    (breakpoints d (threshold d encI y a)).card ≤ d / 2 + 2 := by
  let R := (range (d / 2 + 1)).image (fun z ↦ 2 * z)
  have hsub : breakpoints d (threshold d encI y a) ⊆ insert d R := by
    intro t ht
    simp only [breakpoints, mem_insert, mem_image, mem_univ, true_and] at ht
    rcases ht with rfl | rfl | ⟨i, rfl⟩
    · exact mem_insert_of_mem (mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩)
    · exact mem_insert_self ..
    · let z := hammingDist (encI (a i)) (y i)
      change min (2 * z) d ∈ insert d R
      rcases le_total d (2 * z) with h | h
      · simp [min_eq_right h]
      · rw [min_eq_left h]
        exact mem_insert_of_mem (mem_image.mpr ⟨z, mem_range.mpr (by omega), rfl⟩)
  have hR : R.card ≤ d / 2 + 1 := card_image_le.trans_eq (card_range _)
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ hR))

private def erasedAt (t : Fin N → ℕ) (a : Fin N → A) (v : ℕ) (i : Fin N) : Option A :=
  if v < t i then none else some (a i)

omit [DecidableEq A] in
private lemma breakpoint_represents (t : Fin N → ℕ) (a : Fin N → A) (k : Fin d) :
    ∃ v ∈ breakpoints d t, erasedAt t a v = thresholdWord t a k := by
  let S := (breakpoints d t).filter (· ≤ k.val)
  have hne : S.Nonempty := ⟨0, by simp [S, breakpoints]⟩
  let v := S.max' hne
  have hv : v ∈ S := max'_mem _ _
  obtain ⟨hvQ, hvk⟩ := mem_filter.mp hv
  refine ⟨v, hvQ, funext fun i ↦ ?_⟩
  have he : v < t i ↔ k.val < t i := by
    refine ⟨fun h ↦ ?_, fun h ↦ hvk.trans_lt h⟩
    by_contra! hh
    have hmem : t i ∈ S := mem_filter.mpr ⟨by simp [breakpoints], hh⟩
    exact h.not_ge (le_max' _ _ hmem)
  simp [erasedAt, thresholdWord, he]

-- Choose the least threshold among all those attaining the smallest physical distance.
private def bestThreshold (Q : Finset ℕ) (hQ : Q.Nonempty) (f : ℕ → ℕ) : ℕ :=
  let a := (Q.image f).min' (hQ.image f)
  (Q.filter fun q ↦ f q = a).min' (by
    obtain ⟨q, hq, hqa⟩ := mem_image.mp (min'_mem (Q.image f) (hQ.image f))
    exact ⟨q, mem_filter.mpr ⟨hq, hqa⟩⟩)

private lemma bestThreshold_le (Q : Finset ℕ) (hQ : Q.Nonempty) (f : ℕ → ℕ) {q} (hq : q ∈ Q) :
    f (bestThreshold Q hQ f) ≤ f q := by
  let z := (Q.image f).min' (hQ.image f)
  have hm : bestThreshold Q hQ f ∈ Q.filter (fun q ↦ f q = z) := min'_mem _ _
  exact (mem_filter.mp hm).2.trans_le (min'_le _ _ (mem_image_of_mem _ hq))

/-- **Deterministic generalized minimum-distance decoder.** Decode each received block with
the inner decoder, try the outer errors-and-erasures decoder at every distinct erasure
threshold and both endpoints, and choose a candidate minimizing the physical distance to
the received word.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, §14.3.3, Algorithm 14.3.3. -/
def decode (d : ℕ) (encO : M → Fin N → A) (encI : A → Fin n → F) (inner : (Fin n → F) → A)
    (outer : (Fin N → Option A) → M) (y : Fin N → Fin n → F) : M :=
  let a := inner ∘ y
  let t := threshold d encI y a
  let cand (q : ℕ) := outer (erasedAt t a q)
  cand (bestThreshold (breakpoints d t) (by simp [breakpoints])
    (fun q ↦ physicalDistance encI (encO (cand q)) y))

/-- **Forney’s GMD decoding radius.** Suppose the outer and inner encodings have minimum
distance at least $D$ and $d$, respectively. Use a nearest-codeword inner decoder and an
outer decoder that corrects errors and erasures whenever $2e+s<D$. The deterministic GMD
decoder returns the transmitted message if the received word contains strictly fewer than
$Dd/2$ physical symbol errors.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, §14.3, pp. 293–297. Lemmas 14.3.1–14.3.2 bound expected
error-and-erasure cost; Algorithm 14.3.3 tries the breakpoints and minimizes re-encoded
distance. The book presents the strict half-design-distance guarantee for finite-field
component codes with inner MLD and efficient outer decoding. Here the proof uses arbitrary
encodings with distance lower bounds and supplied decoders satisfying the stated contracts;
it makes no linearity, alphabet-finiteness or running-time claim. -/
theorem decode_eq (encO : M → Fin N → A) (encI : A → Fin n → F) (inner : (Fin n → F) → A)
    (outer : (Fin N → Option A) → M) (hI : ∀ a b, a ≠ b → d ≤ hammingDist (encI a) (encI b))
    (hO : ∀ a b, a ≠ b → D ≤ hammingDist (encO a) (encO b))
    (hML : ∀ y a, hammingDist (encI (inner y)) y ≤ hammingDist (encI a) y)
    (hdec : ∀ m w, weightedCost (encO m) w < D → outer w = m) (m : M) (y : Fin N → Fin n → F)
    (hr : 2 * physicalDistance encI (encO m) y < D * d) : decode d encO encI inner outer y = m := by
  let a := inner ∘ y
  let t := threshold d encI y a
  let cand (q : ℕ) := outer (erasedAt t a q)
  let val (q : ℕ) := physicalDistance encI (encO (cand q)) y
  let Q := breakpoints d t
  have hQ : Q.Nonempty := by simp [Q, breakpoints]
  obtain ⟨k, hk⟩ := exists_good_threshold encI y (encO m) a hI (fun i ↦ hML (y i)) hr
  obtain ⟨v, hv, hpat⟩ := breakpoint_represents t a k
  have hgood : cand v = m := hdec m _ (hpat ▸ hk)
  have hl := bestThreshold_le Q hQ val hv
  change physicalDistance encI (encO (decode d encO encI inner outer y)) y ≤
    physicalDistance encI (encO (cand v)) y at hl
  rw [hgood] at hl
  by_contra hn
  have := separated encO encI hO hI hn y
  omega

end InformationTheory.GMD
