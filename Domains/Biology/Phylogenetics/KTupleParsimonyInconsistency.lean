/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.FelsensteinZone
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators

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
  simp only [pairMass, Fintype.sum_pow, Fintype.prod_ite_zero, funext_iff, forall_and]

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

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

/-- For `k > 0`, let the measurable blocks on a probability space be pairwise independent and
identically distributed; their common mass at each block is the product of its symmetric binary
quartet pattern probabilities. Suppose the generating quartet is `01|23`, its branches to 0 and
2 have change probability `P ∈ [0,1/2]`, the other branches have `0 ≤ Q < 1/2`, and
`Q (1−Q) < P²`. Almost surely, for all sufficiently many blocks, the total Fitch count on the
incorrect quartet `02|13` is strictly below the count on the generating tree. In particular,
no rule for breaking parsimony ties can recover the generating tree on these alignments.

Sources: Galla, Wicke and Fischer, arXiv:1706.05568v3, §1.1.2, Theorem 1 (Steel and Penny);
Felsenstein (1978), equations (16)–(18); the eventual comparison uses the strong law. -/
theorem ae_eventually_wrong {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P Q : ℝ} (hP : P ∈ Set.Icc 0 (1 / 2))
    (hQ₀ : 0 ≤ Q) (hQ : Q < 1 / 2) (hzone : Q * (1 - Q) < P ^ 2) {k : ℕ} (hk : 0 < k)
    (X : ℕ → Ω → Fin k → Fin 4 → Bool) (hm : ∀ i, Measurable (X i))
    (hi : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hw : ∀ x, μ.real (X 0 ⁻¹' {x}) = ∏ i, FelsensteinZone.patternProb P Q P Q Q (x i)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      ∑ i ∈ range n, quartetCost 0 2 1 3 (fun j l => X i ω l j) <
        ∑ i ∈ range n, quartetCost 0 1 2 3 (fun j l => X i ω l j) := by
  let f (x : Fin k → Fin 4 → Bool) : ℝ :=
    (quartetCost 0 1 2 3 (fun j l => x l j) : ℝ) - quartetCost 0 2 1 3 (fun j l => x l j)
  have hpos : 0 < ∫ x, f x ∂(μ.map (X 0)) := by
    rw [integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul, map_measureReal_apply (hm 0) (measurableSet_singleton _), hw,
      f, mul_sub, sum_sub_distrib, sub_pos]
    exact blockScore_wrong_lt hP hQ₀ hQ hzone hk
  filter_upwards [Cslib.MachineLearning.Sampling.tendsto_mcEstimate (measurable_of_finite f)
    Integrable.of_finite hm (fun i => (hi i).map_eq) hind] with ω hω
  filter_upwards [hω.eventually_const_lt hpos, eventually_gt_atTop 0] with n hn hn₀
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  have hs := (mul_pos_iff_of_pos_left (inv_pos.mpr hn')).mp hn
  simp only [f, sum_sub_distrib, sub_pos] at hs
  exact_mod_cast hs

section FiveTaxa

/-- For a decidable alphabet and five observed states, compute the unit-cost Fitch count on
`ab|c|de` (cherries `a,b` and `d,e`, central leaf `c`). Each index is in `Fin 5`; for a binary
tree on all five taxa they are distinct.

Sources: Galla, Wicke and Fischer, arXiv:1706.05568v3, §1.1.1, equation (1), and Table 1. -/
def fiveLeafCost {A : Type*} [DecidableEq A] (a b c d e : Fin 5) (s : Fin 5 → A) : ℕ :=
  (fitch s (node unitCost (node unitCost (leaf a) unitCost (leaf b)) unitCost
    (node unitCost (leaf c) unitCost (node unitCost (leaf d) unitCost (leaf e))))).2

/-- For `r` states and an assignment `s` to all eight vertices of `12|3|45`, multiply the uniform
root weight `1/r` by the seven edge transition weights. A change to any specified other state
has weight `p` on edges to leaves 1 and 4 and `q` elsewhere, with diagonal weight `1−(r−1)t` at
rate `t`. Internal vertices 5, 6 and 7 (zero-based) are the left, central and right vertices.
The weights may be in any division ring. Over the rationals or reals, for `r > 0` and
`p,q ∈ [0,1/r]`, these weights are probabilities.

Sources: Galla, Wicke and Fischer, arXiv:1706.05568v3, §1.1.1 and Figure 6. -/
def fiveSiteWeight {K : Type*} [DivisionRing K] (r : ℕ) (p q : K) (s : Fin 8 → Fin r) : K :=
  let edge (t : K) (u v : Fin 8) := if s u = s v then 1 - (r - 1 : K) * t else t
  (r : K)⁻¹ * edge p 5 0 * edge q 5 1 * edge q 5 6 * edge q 6 2 * edge q 6 7 *
    edge p 7 3 * edge q 7 4

/-- For `r` states, length `k`, parameters `p,q`, and five leaf indices `a,b,c,d,e`, sum the
Fitch scores of the observed words on `ab|c|de` with their product weights on the generating
`12|3|45`, summing over all internal states as well. For `r > 0` and `p,q ∈ [0,1/r]` this is
the expected parsimony score under independent columns of the symmetric `r`-state model.

Sources: Galla, Wicke and Fischer, arXiv:1706.05568v3, equation (2), Figure 6 and Table 1. -/
noncomputable def fiveExpected (r k : ℕ) (p q : ℝ) (a b c d e : Fin 5) : ℝ :=
  ∑ x : Fin k → Fin 8 → Fin r, (∏ i, fiveSiteWeight r p q (x i)) *
    fiveLeafCost a b c d e (fun j i => x i (j.castLE (by decide)))

private theorem fiveExpected_continuous (r k : ℕ) (p : ℝ) (a b c d e : Fin 5) :
    Continuous (fun q => fiveExpected r k p q a b c d e) := by
  unfold fiveExpected
  apply continuous_finsetSum
  intro x _
  apply Continuous.mul _ continuous_const
  apply continuous_finsetProd
  intro i _
  unfold fiveSiteWeight
  dsimp only
  repeat' first | apply Continuous.mul | apply Continuous.sub | exact continuous_const |
    exact continuous_id | split_ifs

private def ShortEqual {r : ℕ} (s : Fin 8 → Fin r) : Prop :=
  s 5 = s 1 ∧ s 5 = s 6 ∧ s 6 = s 2 ∧ s 6 = s 7 ∧ s 7 = s 4

private theorem short_weight {r : ℕ} (hr : 0 < (r : ℝ)) {p : ℝ} (hp : 0 < p)
    (hs : 0 < 1 - (r - 1 : ℝ) * p) (s : Fin 8 → Fin r) :
    (ShortEqual s → 0 < fiveSiteWeight r p 0 s) ∧ (¬ShortEqual s → fiveSiteWeight r p 0 s = 0) := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    simp only [fiveSiteWeight, ite_eq_left h₁, ite_eq_left h₂, ite_eq_left h₃, ite_eq_left h₄,
      ite_eq_left h₅, mul_zero, sub_zero, mul_one]
    split_ifs <;> positivity
  · intro h
    unfold ShortEqual at h
    simp only [fiveSiteWeight, mul_zero, sub_zero]
    split_ifs <;> simp_all

private theorem short_cost {A : Type*} [DecidableEq A] (s : Fin 5 → A)
    (hab : s 1 = s 2) (hbe : s 2 = s 4) :
    (fiveLeafCost 0 1 2 3 4 s : ℝ) - fiveLeafCost 0 3 4 1 2 s =
      (if s 0 = s 3 ∧ s 0 ≠ s 1 then 1 else 0) := by
  by_cases h₁ : s 0 = s 1 <;> by_cases h₂ : s 0 = s 3 <;> by_cases h₃ : s 1 = s 3 <;>
    simp_all [fiveLeafCost, fitch, Finset.Nonempty, eq_comm]
  norm_num

private theorem five_gap_at_zero {r k : ℕ} (hr : 2 ≤ r) (hk : 0 < k) {p : ℝ} (hp : 0 < p)
    (hs : 0 < 1 - (r - 1 : ℝ) * p) :
    fiveExpected r k p 0 0 3 4 1 2 < fiveExpected r k p 0 0 1 2 3 4 := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  let leaf (x : Fin k → Fin 8 → Fin r) (j : Fin 5) (i : Fin k) := x i (j.castLE (by decide))
  have hcost (x : Fin k → Fin 8 → Fin r) (h : ∀ i, ShortEqual (x i)) :=
    short_cost (leaf x) (funext fun i => (h i).1.symm.trans ((h i).2.1.trans (h i).2.2.1))
      (funext fun i => (h i).2.2.1.symm.trans ((h i).2.2.2.1.trans (h i).2.2.2.2))
  rw [← sub_pos]
  simp only [fiveExpected, ← sum_sub_distrib, ← mul_sub]
  apply sum_pos'
  · intro x _
    by_cases h : ∀ i, ShortEqual (x i)
    · rw [hcost x h]
      apply mul_nonneg (prod_nonneg fun i _ => ((short_weight hr' hp hs _).1 (h i)).le)
      split_ifs <;> norm_num
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [prod_eq_zero (mem_univ i) ((short_weight hr' hp hs _).2 hi), zero_mul]
  · let x : Fin k → Fin 8 → Fin r := fun _ j =>
      if j = 0 ∨ j = 3 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have he : ∀ i, ShortEqual (x i) := fun _ => by norm_num [ShortEqual, x]
    have hne : leaf x 0 ≠ leaf x 1 := by
      intro h
      have := congrArg (fun f : Fin k → Fin r => (f ⟨0, hk⟩).val) h
      norm_num [leaf, x] at this
    refine ⟨x, mem_univ _, ?_⟩
    rw [hcost x he, ite_eq_left (show leaf x 0 = leaf x 3 ∧ leaf x 0 ≠ leaf x 1 from ⟨rfl, hne⟩),
      mul_one]
    exact prod_pos fun i _ => (short_weight hr' hp hs _).1 (he i)

/-- On the five-leaf generating tree `12|3|45`, for every `r ≥ 2` and `k > 0` there are interior
symmetric-model change probabilities `0 < q < p < 1/r` (long pendant edges to leaves 1 and 4)
for which `14|5|23` has strictly smaller expected whole-word Fitch score than the generating tree.
In particular this holds for `r = 2,4` and `k = 2,3`. At `q = 0` the three short leaves have
identical words and the rival gains one when the two long words agree but differ from them;
the expected gap persists for sufficiently small positive `q`.

Sources: Galla, Wicke and Fischer, arXiv:1706.05568v3, Theorems 2–3 and Figure 6 for the four
specified cases; the generalization and continuity argument are derived here. -/
theorem fiveTaxon_inconsistent {r k : ℕ} (hr : 2 ≤ r) (hk : 0 < k) :
    ∃ p q : ℝ, 0 < q ∧ q < p ∧ p < 1 / (r : ℝ) ∧
      fiveExpected r k p q 0 3 4 1 2 < fiveExpected r k p q 0 1 2 3 4 := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  let p := (1 / (r : ℝ)) / 2
  have hp : 0 < p := by dsimp [p]; positivity
  have hp' : p < 1 / (r : ℝ) := half_lt_self (by positivity)
  have hstay : 0 < 1 - (r - 1 : ℝ) * p := by
    dsimp [p]
    field_simp
    linarith
  have hev := (fiveExpected_continuous r k p 0 3 4 1 2).continuousAt.eventually_lt
    (fiveExpected_continuous r k p 0 1 2 3 4).continuousAt (five_gap_at_zero hr hk hp hstay)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hmin := lt_min hp hε
  let q := min p ε / 2
  have hq : 0 < q := half_pos hmin
  have hqmin : q < min p ε := half_lt_self hmin
  refine ⟨p, q, hq, hqmin.trans_le (min_le_left p ε), hp', hball ?_⟩
  simpa [Real.dist_eq, abs_of_pos hq] using hqmin.trans_le (min_le_right p ε)

/-- For five taxa use the symmetric binary model with uniform root on `12|3|45`, change
probability `91/256` on pendant edges 1 and 4, and `1/10` on the other five edges. For any
zero-based leaf labels `a,b,c,d,e` and natural `k`, sum the unit-cost Fitch score on `ab|c|de`
over all ordered blocks of `k` sites, using the product of the individual pattern probabilities.
Each leaf-pattern probability sums the joint site weight over the three unobserved vertices.

Sources: Galla, Wicke and Fischer, arXiv:1706.05568v3, equation (2), Figure 6 and the witness
in the proof of Theorem 2. -/
def fiveTaxonBlockScore (k : ℕ) (a b c d e : Fin 5) : ℚ :=
  ∑ x : Fin k → Fin 5 → Fin 2,
    (∏ i, ∑ h : Fin 3 → Fin 2, fiveSiteWeight 2 (91 / 256 : ℚ) (1 / 10) (Fin.append (x i) h)) *
      fiveLeafCost a b c d e (fun j i => x i j)

private theorem cast_siteWeight (r : ℕ) (p q : ℚ) (s : Fin 8 → Fin r) :
    ((fiveSiteWeight r p q s : ℚ) : ℝ) = fiveSiteWeight r (p : ℝ) (q : ℝ) s := by
  have hedge (t : ℚ) (i j : Fin 8) :
      ((if s i = s j then 1 - ((r : ℚ) - 1) * t else t : ℚ) : ℝ) =
        (if s i = s j then 1 - ((r : ℝ) - 1) * (t : ℝ) else t) := by
    by_cases h : s i = s j <;> simp [h]
  simp only [fiveSiteWeight, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, hedge]

/-- On `12|3|45` with binary states, uniform root, change probability `91/256` on the long
branches to leaves 1 and 4, and `1/10` on the five other edges, the real expected score equals
the rational score after casting to the reals, for every natural block length (including zero)
and any zero-based leaf indices `a,b,c,d,e`. Summing first over the three internal states of
each independent site leaves the same Fitch count on the observed words.

Sources: derived here from Galla, Wicke and Fischer, arXiv:1706.05568v3, §1.1.1, equation (2),
Figure 6 and the witness in the proof of Theorem 2. -/
theorem fiveExpected_eq_fiveTaxonBlockScore (k : ℕ) (a b c d e : Fin 5) :
    fiveExpected 2 k (91 / 256) (1 / 10) a b c d e = (fiveTaxonBlockScore k a b c d e : ℝ) := by
  let E : ((Fin k → Fin 5 → Fin 2) × (Fin k → Fin 3 → Fin 2)) ≃ (Fin k → Fin 8 → Fin 2) :=
    (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Fin 5 → Fin 2)
      (fun _ => Fin 3 → Fin 2)).symm.trans (Equiv.piCongrRight fun _ => Fin.appendEquiv 5 3)
  unfold fiveExpected
  rw [← E.sum_comp, Fintype.sum_prod_type]
  change (∑ x : Fin k → Fin 5 → Fin 2, ∑ h : Fin k → Fin 3 → Fin 2,
    (∏ i, fiveSiteWeight 2 (91 / 256 : ℝ) (1 / 10) (Fin.append (x i) (h i))) *
    fiveLeafCost a b c d e (fun j i => Fin.append (x i) (h i) (Fin.castAdd 3 j))) = _
  simp only [Fin.append_left, ← Finset.sum_mul, fiveTaxonBlockScore, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_prod, Rat.cast_natCast, cast_siteWeight, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one,
    Fintype.prod_sum]

-- Keep the arithmetic in the finite witness integral until the final division. Reindexing a
-- block by its base-32 digits also avoids enumerating a function-valued finite type in the kernel.
private def completeNumerator (s : Fin 8 → Fin 2) : ℕ :=
  let edge (same change : ℕ) (i j : Fin 8) := if s i = s j then same else change
  edge 165 91 5 0 * edge 9 1 5 1 * edge 9 1 5 6 * edge 9 1 6 2 * edge 9 1 6 7 *
    edge 165 91 7 3 * edge 9 1 7 4

private theorem weight_eq_num (s : Fin 8 → Fin 2) :
    fiveSiteWeight 2 (91 / 256 : ℚ) (1 / 10) s = (completeNumerator s : ℚ) / 13107200000 := by
  unfold fiveSiteWeight completeNumerator
  dsimp only
  split_ifs <;> norm_num

private def hiddenCodes : Fin 8 ≃ (Fin 3 → Fin 2) :=
  (finFunctionFinEquiv (m := 2) (n := 3)).symm

private def leafNumerator (s : Fin 5 → Fin 2) : ℕ :=
  ∑ n : Fin 8, completeNumerator (Fin.append s (hiddenCodes n))

private theorem marginal_eq_num (s : Fin 5 → Fin 2) :
    (∑ h : Fin 3 → Fin 2, fiveSiteWeight 2 (91 / 256 : ℚ) (1 / 10) (Fin.append s h)) =
      (leafNumerator s : ℚ) / 13107200000 := by
  rw [← hiddenCodes.sum_comp]
  simp only [weight_eq_num, leafNumerator, Nat.cast_sum, sum_div]

private def siteCodes : Fin 32 ≃ (Fin 5 → Fin 2) :=
  (finFunctionFinEquiv (m := 2) (n := 5)).symm

private def sumBlocks : (k : ℕ) → ((Fin k → Fin 5 → Fin 2) → ℕ) → ℕ
  | 0, f => f Fin.elim0
  | k + 1, f => (List.ofFn fun n : Fin 32 => leafNumerator (siteCodes n) *
      sumBlocks k (fun x => f (Fin.cons (siteCodes n) x))).sum

private theorem sumBlocks_eq (k : ℕ) (f : (Fin k → Fin 5 → Fin 2) → ℕ) :
    sumBlocks k f = ∑ x, (∏ i, leafNumerator (x i)) * f x := by
  induction k with
  | zero =>
    simp only [sumBlocks, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact congrArg f (Subsingleton.elim _ _)
  | succ k ih =>
    let g (s : Fin 5 → Fin 2) := leafNumerator s * sumBlocks k (fun x => f (Fin.cons s x))
    calc
      _ = ∑ n : Fin 32, g (siteCodes n) := Fin.sum_ofFn (fun n => g (siteCodes n))
      _ = ∑ s : Fin 5 → Fin 2, g s := siteCodes.sum_comp g
      _ = _ := by
        dsimp only [g]
        rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin 5 → Fin 2)).sum_comp,
          Fintype.sum_prod_type]
        simp only [ih, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
          mul_sum, mul_assoc]

private def blockNumerator (k : ℕ) (a b c d e : Fin 5) : ℕ :=
  sumBlocks k (fun x => fiveLeafCost a b c d e fun j i => x i j)

private theorem score_eq_num (k : ℕ) (a b c d e : Fin 5) :
    fiveTaxonBlockScore k a b c d e = (blockNumerator k a b c d e : ℚ) / 13107200000 ^ k := by
  simp only [fiveTaxonBlockScore, marginal_eq_num, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, div_mul_eq_mul_div, blockNumerator, sumBlocks_eq,
    Nat.cast_sum, Nat.cast_mul, Nat.cast_prod, sum_div]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
-- Kernel evaluation adds the scaled weights of all 1024 ordered pairs of leaf patterns per tree.
/-- In the binary model on `12|3|45`, leaves 1 and 4 have long pendant branches (`p = 91/256`);
all other edges have `q = 1/10`. The generating tree's expected score is `5124899/5120000` for
one site and `46085816200981/26214400000000` for two-site blocks. For two-site blocks on each
of `53|2|41` and `14|5|23`, the expected score is `11446769392093/6553600000000`.

Sources: tree labels, parameters and score definition from Galla, Wicke and Fischer,
arXiv:1706.05568v3, equation (2), Table 1 and the proof of Theorem 2; exact values derived here. -/
theorem fiveTaxonPairScore_witness :
    fiveTaxonBlockScore 1 0 1 2 3 4 = 5124899 / 5120000 ∧
    fiveTaxonBlockScore 2 0 1 2 3 4 = 46085816200981 / 26214400000000 ∧
    fiveTaxonBlockScore 2 4 2 1 3 0 = 11446769392093 / 6553600000000 ∧
    fiveTaxonBlockScore 2 0 3 4 1 2 = 11446769392093 / 6553600000000 := by
  have h₀ : blockNumerator 1 0 1 2 3 4 = 13119741440 := by decide +kernel
  have h₁ : blockNumerator 2 0 1 2 3 4 = 302028005054749081600 := by decide +kernel
  have h₃ : blockNumerator 2 4 2 1 3 0 = 300070191552082739200 := by decide +kernel
  have h₆ : blockNumerator 2 0 3 4 1 2 = 300070191552082739200 := by decide +kernel
  norm_num [score_eq_num, h₀, h₁, h₃, h₆]

/-- For two independent sites on five taxa in the symmetric binary model on `12|3|45`, with
`p = 91/256` on leaves 1 and 4 and `q = 1/10` elsewhere, both `53|2|41` and `14|5|23` have
strictly smaller expected Fitch score than the generating tree. Thus it is not a minimizer.

Sources: Galla, Wicke and Fischer, arXiv:1706.05568v3, Theorem 2, equation (3) and Table 1. -/
theorem fiveTaxonPairScore_wrong_lt :
    fiveTaxonBlockScore 2 4 2 1 3 0 < fiveTaxonBlockScore 2 0 1 2 3 4 ∧
    fiveTaxonBlockScore 2 0 3 4 1 2 < fiveTaxonBlockScore 2 0 1 2 3 4 := by
  obtain ⟨_, h₁, h₃, h₆⟩ := fiveTaxonPairScore_witness
  rw [h₁, h₃, h₆]
  norm_num

end FiveTaxa

end Domains.Biology.Phylogenetics.KTupleParsimony
