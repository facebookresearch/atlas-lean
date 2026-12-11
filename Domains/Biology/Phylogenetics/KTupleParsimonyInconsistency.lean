/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.FelsensteinZone
public import MathlibExt.Probability.FiniteProductEvent

/-!
# Maximum parsimony on nonoverlapping blocks of quartet sites

Score a whole word as one character: an edge costs one when its endpoint words differ, even
if they differ at several positions. For independent sites the probability that both pairs of
a split agree throughout a word is the corresponding single-site probability raised to the
word length. Constant patterns satisfy every pairing, so cancel from score differences.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.KTupleParsimony

open Cslib.Bioinformatics.Phylogenetics FelsensteinPruning Tree Parsimony

variable {S : Type*} [DecidableEq S]

/-- For any decidable alphabet and labels `a,b,c,d` in `Fin 4`, this is the Fitch count for
one character `s` on the unit-cost topology `ab|cd`. With distinct labels this is a resolved
quartet. The alphabet may itself consist of words, which Fitch compares as whole states.

Sources: Galla, Wicke and Fischer, arXiv:1706.05568v3, §1.1.1, equation (1);
Fitch, Systematic Zoology 20 (1971), 406–416. -/
def quartetCost (a b c d : Fin 4) (s : Fin 4 → S) : ℕ :=
  (fitch s (node unitCost (node unitCost (leaf a) unitCost (leaf b)) unitCost
    (node unitCost (leaf c) unitCost (leaf d)))).2

private theorem cost_difference (a b c d : Fin 4) (s : Fin 4 → S) :
    (quartetCost a b c d s : ℝ) - quartetCost a c b d s =
      (if s a = s c ∧ s b = s d then 1 else 0) -
      (if s a = s b ∧ s c = s d then 1 else 0) := by
  by_cases h₁ : s a = s b <;> by_cases h₂ : s a = s c <;> by_cases h₃ : s a = s d <;>
    by_cases h₄ : s b = s c <;> by_cases h₅ : s b = s d <;> by_cases h₆ : s c = s d <;>
    simp_all [quartetCost, fitch, Finset.Nonempty, eq_comm] <;> norm_num

private theorem weighted_difference {ι : Type*} [Fintype ι] (w : ι → ℝ) (s : ι → Fin 4 → S)
    (a b c d : Fin 4) :
    (∑ x, w x * quartetCost a b c d (s x)) - (∑ x, w x * quartetCost a c b d (s x)) =
      (∑ x, if s x a = s x c ∧ s x b = s x d then w x else 0) -
      (∑ x, if s x a = s x b ∧ s x c = s x d then w x else 0) := by
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_sub, cost_difference, mul_sub]
  split_ifs <;> simp

variable [Fintype S]

/-- For real weights `w` on patterns on four labeled taxa over a finite decidable alphabet,
`pairMass` sums `w` over patterns with `a=b` and `c=d` in state. Constant patterns are included.
For nonnegative weights of total mass one it is the probability of this event.

Sources: derived here from the quartet comparison in Galla, Wicke and Fischer,
arXiv:1706.05568v3, §1.1.2, Theorem 1 (Steel and Penny). -/
noncomputable def pairMass (w : (Fin 4 → S) → ℝ) (a b c d : Fin 4) : ℝ :=
  ∑ s, if s a = s b ∧ s c = s d then w s else 0

/-- For a finite decidable alphabet, labels `a,b,c,d` in `Fin 4`, block length `k`, and real
site weights `w`, sum the Fitch count on `ab|cd` of the four length-`k` words, weighting each
block by the product of its column weights. This is the expected parsimony score of one block
when the columns are independent with common nonnegative law `w` of total mass one.

Sources: Galla, Wicke and Fischer, arXiv:1706.05568v3, §1.1.1, equation (2). -/
noncomputable def blockScore (w : (Fin 4 → S) → ℝ) (k : ℕ) (a b c d : Fin 4) : ℝ :=
  ∑ x : Fin k → Fin 4 → S, (∏ i, w (x i)) * quartetCost a b c d (fun j i => x i j)

private theorem wordPairMass (w : (Fin 4 → S) → ℝ) (k : ℕ) (a b c d : Fin 4) :
    (∑ x : Fin k → Fin 4 → S,
      if (fun i => x i a) = (fun i => x i b) ∧ (fun i => x i c) = (fun i => x i d)
      then ∏ i, w (x i) else 0) = (pairMass w a b c d) ^ k := by
  simpa only [funext_iff, forall_and, pairMass] using
    Fintype.sum_prod_ite_forall w (fun s => s a = s b ∧ s c = s d) k

/-- For any natural `k`, any real weights on the quartet patterns of a finite decidable
alphabet and labels `a,b,c,d`, the `k`-site Fitch score on `ab|cd` minus that on `ac|bd` is
the `k`th power of the single-site `ac|bd` pair-agreement weight minus that for `ab|cd`.
No normalization or sign assumption is needed for this algebraic identity.

Sources: derived here from Galla, Wicke and Fischer, arXiv:1706.05568v3, equation (2)
and §1.1.2, Theorem 1 (Steel and Penny). -/
theorem blockScore_sub (w : (Fin 4 → S) → ℝ) (k : ℕ) (a b c d : Fin 4) :
    blockScore w k a b c d - blockScore w k a c b d =
      pairMass w a c b d ^ k - pairMass w a b c d ^ k := by
  unfold blockScore
  rw [weighted_difference, wordPairMass, wordPairMass]

/-- **Four-taxon block equivalence, in expected scores.** For every positive block length, any
nonnegative site weights on the patterns of a finite decidable alphabet, and labels `a,b,c,d`,
`ab|cd` has strictly smaller product-weighted block score than `ac|bd` iff its single-site
score is strictly smaller. Relabeling gives each pair of distinct quartet resolutions. For
a normalized law these are the expectations for nonoverlapping blocks of independent sites.

Sources: Galla, Wicke and Fischer, arXiv:1706.05568v3, Theorem 1, credited to Steel and Penny. -/
theorem blockScore_lt_iff {w : (Fin 4 → S) → ℝ} (hw : ∀ s, 0 ≤ w s) {k : ℕ} (hk : 0 < k)
    (a b c d : Fin 4) :
    blockScore w k a b c d < blockScore w k a c b d ↔
      (∑ s, w s * quartetCost a b c d s) < ∑ s, w s * quartetCost a c b d s := by
  have hnn (i j l m : Fin 4) : 0 ≤ pairMass w i j l m := by
    apply Finset.sum_nonneg
    intro s _
    split_ifs <;> simp [hw]
  have h := weighted_difference w id a b c d
  change _ - _ = pairMass w a c b d - pairMass w a b c d at h
  simp only [id_eq] at h
  rw [← sub_neg, blockScore_sub, sub_neg, pow_lt_pow_iff_left₀ (hnn a c b d) (hnn a b c d) hk.ne']
  rw [← sub_neg (a := ∑ s, w s * quartetCost a b c d s), h, sub_neg]

/-- In the symmetric binary quartet `01|23`, put change probability `P ∈ [0,1/2]` on branches
0 and 2, and `0 ≤ Q < 1/2` on the others. If `Q (1−Q) < P²`, then for every positive block
length `k`, the wrong split `02|13` has strictly smaller expected parsimony score than the
generating tree under independent sites with those parameters.

Sources: Galla, Wicke and Fischer, arXiv:1706.05568v3, §1.1.2, Theorem 1 and its corollary;
Felsenstein, Systematic Zoology 27 (1978), 401–410, equations (16)–(18). -/
theorem blockScore_wrong_lt {P Q : ℝ} (hP : P ∈ Set.Icc 0 (1 / 2))
    (hQ₀ : 0 ≤ Q) (hQ : Q < 1 / 2) (hzone : Q * (1 - Q) < P ^ 2) {k : ℕ} (hk : 0 < k) :
    blockScore (FelsensteinZone.patternProb P Q P Q Q) k 0 2 1 3 <
      blockScore (FelsensteinZone.patternProb P Q P Q Q) k 0 1 2 3 := by
  have hP' : P ∈ Set.Icc 0 1 := ⟨hP.1, by linarith [hP.2]⟩
  have hQ' : Q ∈ Set.Icc 0 1 := ⟨hQ₀, by linarith⟩
  apply (blockScore_lt_iff (FelsensteinZone.patternProb_nonneg hP' hQ' hP' hQ' hQ') hk 0 2 1 3).2
  exact (FelsensteinZone.expectedScore_wrong_lt hQ₀ hQ hzone).1

section FiveTaxa

-- Root at the left cherry of 12|3|45. A change on pendant edges 1 and 4 has numerator
-- 91 (denominator 256); on the five other edges its numerator is 1 (denominator 10).
private def edgeWeight (same change : ℕ) (a b : Bool) : ℕ := if a = b then same else change

private def sumBit (f : Bool → ℕ) : ℕ := f false + f true

private def siteWeight (s : Fin 5 → Bool) : ℕ :=
  sumBit fun u => sumBit fun v => sumBit fun z =>
    edgeWeight 165 91 u (s 0) * edgeWeight 9 1 u (s 1) * edgeWeight 9 1 u v *
      edgeWeight 9 1 v (s 2) * edgeWeight 9 1 v z * edgeWeight 165 91 z (s 3) *
      edgeWeight 9 1 z (s 4)

private def binaryPatterns : List (Fin 5 → Bool) := do
  let a ← [false, true]
  let b ← [false, true]
  let c ← [false, true]
  let d ← [false, true]
  let e ← [false, true]
  return ![a, b, c, d, e]

private def fiveCost {A : Type*} [DecidableEq A] (a b c d e : Fin 5) (s : Fin 5 → A) : ℕ :=
  (fitch s (node unitCost (node unitCost (leaf a) unitCost (leaf b)) unitCost
    (node unitCost (leaf c) unitCost (node unitCost (leaf d) unitCost (leaf e))))).2

private def pairNumerator (a b c d e : Fin 5) : ℕ :=
  let sites := binaryPatterns.map fun s => (s, siteWeight s)
  (sites.map fun x => (sites.map fun y =>
    x.2 * y.2 * fiveCost a b c d e (fun i => (x.1 i, y.1 i))).sum).sum

/-- For five taxa, use the symmetric binary model with uniform root on `12|3|45`, change
probability `91/256` on pendant edges 1 and 4, and `1/10` on the other five edges. For any
zero-based leaf labels `a,b,c,d,e`, sum the unit-cost Fitch score on `ab|c|de` over all ordered
pairs of independent binary site patterns, weighting them by the product of their probabilities.
The per-site common denominator is `2 * 256² * 10⁵`, including the uniform root.

Sources: Galla, Wicke and Fischer, arXiv:1706.05568v3, equation (2), Figure 6 and the witness
in the proof of Theorem 2. -/
def fiveTaxonPairScore (a b c d e : Fin 5) : ℚ :=
  (pairNumerator a b c d e : ℚ) / (2 * 256 ^ 2 * 10 ^ 5) ^ 2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
/-- At the five-taxon binary witness (`p = 91/256`, `q = 1/10`, generating topology `12|3|45`),
the expected two-site scores of the generating tree and both trees `53|2|41`, `14|5|23` are the
following rational numbers. The two alternative scores are equal and smaller than the first.

Sources: tree labels, parameters and score definition from Galla, Wicke and Fischer,
arXiv:1706.05568v3, equation (2), Table 1 and the proof of Theorem 2; exact values derived here. -/
theorem fiveTaxonPairScore_witness :
    fiveTaxonPairScore 0 1 2 3 4 = 46085816200981 / 26214400000000 ∧
    fiveTaxonPairScore 4 2 1 3 0 = 11446769392093 / 6553600000000 ∧
    fiveTaxonPairScore 0 3 4 1 2 = 11446769392093 / 6553600000000 := by
  have h₁ : pairNumerator 0 1 2 3 4 = 302028005054749081600 := by decide +kernel
  have h₃ : pairNumerator 4 2 1 3 0 = 300070191552082739200 := by decide +kernel
  have h₆ : pairNumerator 0 3 4 1 2 = 300070191552082739200 := by decide +kernel
  norm_num [fiveTaxonPairScore, h₁, h₃, h₆]

/-- For two independent sites on five taxa in the symmetric binary model on `12|3|45`, with
`p = 91/256` on leaves 1 and 4 and `q = 1/10` elsewhere, both `53|2|41` and `14|5|23` have
strictly smaller expected Fitch score than the generating tree. Thus it is not a minimizer.

Sources: Galla, Wicke and Fischer, arXiv:1706.05568v3, Theorem 2, equation (3) and Table 1. -/
theorem fiveTaxonPairScore_wrong_lt :
    fiveTaxonPairScore 4 2 1 3 0 < fiveTaxonPairScore 0 1 2 3 4 ∧
    fiveTaxonPairScore 0 3 4 1 2 < fiveTaxonPairScore 0 1 2 3 4 := by
  obtain ⟨h₁, h₃, h₆⟩ := fiveTaxonPairScore_witness
  rw [h₁, h₃, h₆]
  norm_num

end FiveTaxa

end Domains.Biology.Phylogenetics.KTupleParsimony
