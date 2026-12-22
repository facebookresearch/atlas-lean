/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Extremal shared seeds for binary responses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.5.4, Proposition 3.28, pp. 68–69. Vadhan treats independent
pairs to bound fluctuations. This extremal dependence construction instead preserves only the
one-coordinate marginals.
-/

@[expose] public section
namespace MathlibExt.Probability.NestedSeedEventCoupling
open Finset
variable {I : Type*} [Fintype I] {N : ℕ}

/-- **Initial-segment seed event.** Among $N$ equally likely seeds, use the first $k$ for a
positive response (or all if $k>N$). Sharing this order across coordinates makes the positive
events nested while retaining each feasible marginal count.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.5.4, Proposition 3.28, pp. 68–69. Vadhan defines pairwise
independence of output tables. This coupling instead aligns their underlying seed events. -/
def initial (N k : ℕ) := univ.filter (fun r : Fin N ↦ r.val < k)

private theorem size (k : ℕ) (hk : k ≤ N) : #(initial N k) = k := by
  unfold initial; rw [card_filter,Fin.sum_univ_eq_sum_range (fun i ↦ if i<k then (1:ℕ) else 0) N,
    ← sum_filter]; have e : (range N).filter (fun i ↦ i<k) = range k := by ext i; simp; omega
  simp [e]

/-- **Simultaneous pairwise optima.** For two finite seed events of sizes $k,l$, the most
possible simultaneous positive responses is $\min(k,l)$ and disagreements are at least
$|k-l|$. Initial segments attain the overlap bound for all pairs with one common rank order.
Equality for any pair of arbitrary events holds exactly when one contains the other.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.5.4, Proposition 3.28, pp. 68–69. The book requires products
of marginal probabilities for independence. These sharp extrema over dependent couplings are
derived here. -/
theorem pair (S T : Finset (Fin N)) :
    let k := S.card; let l := T.card
    #(S ∩ T) ≤ min k l ∧ #(initial N k ∩ initial N l) = min k l ∧
      k-l+(l-k) ≤ #(S \ T)+#(T \ S) ∧ (#(S ∩ T) = min k l ↔ S ⊆ T ∨ T ⊆ S) := by
  intro k l
  have a : #(S ∩ T) ≤ k := card_le_card inter_subset_left
  have b : #(S ∩ T) ≤ l := card_le_card inter_subset_right
  have eq : initial N k ∩ initial N l = initial N (min k l) := by ext; simp [initial,lt_min_iff]
  refine ⟨le_min a b,eq ▸ size _ (le_trans (min_le_left ..)
    (by simpa [k] using card_le_univ S)),?_,?_⟩
  · rw [card_sdiff,card_sdiff,inter_comm T S]; change k-l+(l-k) ≤ k-_+(l-_); omega
  · constructor
    · intro h; rcases le_total k l with le|le
      · left; have e := eq_of_subset_of_card_le (inter_subset_left (s₁ := S) (s₂ := T))
          (by rw [h,min_eq_left le])
        exact e ▸ (inter_subset_right (s₁ := S) (s₂ := T))
      · right; have e := eq_of_subset_of_card_le (inter_subset_right (s₁ := S) (s₂ := T))
          (by rw [h,min_eq_right le])
        exact e ▸ (inter_subset_left (s₁ := S) (s₂ := T))
    · rintro (sub|sub)
      · rw [inter_eq_left.mpr sub,min_eq_left (card_le_card sub)]
      · rw [inter_eq_right.mpr sub,min_eq_right (card_le_card sub)]

/-- **Weighted response on one seed.** Sum the coordinate weights for all positive events
at the specified seed. Nonnegative weights are required only for the extremal inequality.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.5.4, Proposition 3.28, pp. 68–69. The book sums sampled
variables in its tail estimate. This notation records shared-seed dependence explicitly. -/
noncomputable def response (w : I → ℝ) (E : I → Finset (Fin N)) (r : Fin N) :=
  ∑ i, if r ∈ E i then w i else 0

private theorem square (w : I → ℝ) (E : I → Finset (Fin N)) :
    (∑ r, (response w E r)^2) = ∑ i, ∑ j, (w i*w j)*(#(E i ∩ E j):ℝ) := by
  unfold response; simp_rw [pow_two,sum_mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
  rw [sum_comm]; apply sum_congr rfl; intro j _
  have e r : (if r ∈ E i then w i else 0)*(if r ∈ E j then w j else 0) =
      if r ∈ E i ∩ E j then w i*w j else 0 := by
    by_cases a : r ∈ E i <;> by_cases b : r ∈ E j <;> simp [a,b]
  simp_rw [e]; rw [← sum_filter,filter_mem_eq_of_subset (subset_univ _),sum_const]; simp [mul_comm]

-- For `N > 0`, dividing both sums by `N` gives the corresponding identities for the first and
-- second moments under the uniform law on the seeds, hence the same variance maximisers.
/-- **Maximum weighted sum of squares and equality.** Let $N\ge0$, let $(E_i)$ be a finite
family of subsets of the $N$ seeds $\{0,\dots,N-1\}$ with nonnegative weights $w_i$, and let
$R_E(r)$ be the sum of the $w_i$ over the $i$ with $r\in E_i$. Let $F_i$ be the set of the first
$|E_i|$ seeds. Counting over seeds, with no normalisation: $\sum_r R_F(r)=\sum_r R_E(r)$, and
$\sum_r R_F(r)^2-\sum_r R_E(r)^2=\sum_{i,j} w_iw_j\,(\min(|E_i|,|E_j|)-|E_i\cap E_j|)$, the
sum running over ordered pairs $(i,j)$. The two sums of squares are equal iff
$E_i\subseteq E_j$ or $E_j\subseteq E_i$ for all $i,j$ with $w_i>0$ and $w_j>0$; events of zero
weight may be arbitrary.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.5.4, Proposition 3.28, pp. 68–69. Proposition 3.28 uses
pairwise independence to control variance. The optimization here imposes no independence
requirement. -/
theorem extreme (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (E : I → Finset (Fin N)) :
    let F := fun i ↦ initial N (E i).card
    (∑ r, response w F r) = ∑ r, response w E r ∧
    (∑ r, (response w F r)^2) - (∑ r, (response w E r)^2) =
      ∑ i, ∑ j, (w i*w j)*((min (E i).card (E j).card : ℕ) - (#(E i ∩ E j):ℝ)) ∧
    ((∑ r, (response w F r)^2) = (∑ r, (response w E r)^2) ↔
      ∀ i j, 0 < w i → 0 < w j → E i ⊆ E j ∨ E j ⊆ E i) := by
  intro F
  have m (A : I → Finset (Fin N)) : (∑ r, response w A r) = ∑ i, (A i).card*w i := by
    unfold response; rw [sum_comm]; apply sum_congr rfl; intro i _
    rw [← sum_filter,sum_const]; simp
  have fi i : (F i).card = (E i).card := size _ (by simpa using card_le_univ (E i))
  refine ⟨by simp only [m,fi],?_,?_⟩
  all_goals
    have inter (i j : I) : #(F i ∩ F j) = min (E i).card (E j).card := (pair (E i) (E j)).2.1
    rw [square,square]; simp_rw [inter]
  · simp_rw [mul_sub,sum_sub_distrib]
  · have gap i j : 0 ≤ w i*w j*((min (E i).card (E j).card : ℕ) - (#(E i ∩ E j):ℝ)) := by
      apply mul_nonneg (mul_nonneg (hw i) (hw j))
      exact sub_nonneg.mpr (by exact_mod_cast (pair (E i) (E j)).1)
    rw [← sub_eq_zero,← sum_sub_distrib]; simp_rw [← sum_sub_distrib,← mul_sub]
    rw [sum_eq_zero_iff_of_nonneg (fun i _ ↦ sum_nonneg fun j _ ↦ gap i j)]
    simp only [mem_univ,true_implies]
    constructor
    · intro h i j hi hj
      have eq := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ gap i j)).mp (h i) j (mem_univ j)
      have z := (mul_eq_zero.mp eq).resolve_left (mul_pos hi hj).ne'; apply (pair _ _).2.2.2.mp
      exact_mod_cast (sub_eq_zero.mp z).symm
    · intro h i; apply sum_eq_zero; intro j _; by_cases a : w i=0; · simp [a]
      by_cases b : w j=0; · simp [b]
      rw [((pair _ _).2.2.2.mpr (h i j ((hw i).lt_of_ne (Ne.symm a))
        ((hw j).lt_of_ne (Ne.symm b)))),sub_self,mul_zero]

end MathlibExt.Probability.NestedSeedEventCoupling
