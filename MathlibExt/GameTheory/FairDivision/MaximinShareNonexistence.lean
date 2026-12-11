/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.Indivisible
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Maximin share allocations need not exist

Agents form a type `ι` and goods a finite type `γ`. Agent `i` values a good `g` at `v i g`, a real
number, and a bundle at the sum of its goods' values (`bundleValue`); `maximinShare v i` is agent
`i`'s maximin share, and an allocation `A` gives agent `i` at least her maximin share when
`maximinShare v i ≤ value v A i`.

## Main definitions

* `nineGoodsValuation`: the instance of Feige, Sapir and Tauber with three agents and nine goods.

## Main results

* `maximinShare_allocation_not_exists_nineGoods`: in `nineGoodsValuation` every agent's maximin
  share is `40` and every allocation gives some agent at most `39`, so no allocation gives every
  agent her maximin share.
* `exists_maximinShare_allocation_of_shared_valuation`: some allocation gives every agent at least
  her maximin share when all agents but one share one valuation, in particular when there are at
  most two agents.

## Implementation notes

That every allocation of `nineGoodsValuation` gives some agent at most `39` is checked by
`decide +kernel` on `allocationCheck`, which runs through the `3⁹` allocations good by good,
carrying the three agents' values, in about a second; `allocationCheck_sound` turns the check into
the statement.

## References

* U. Feige, A. Sapir and L. Tauber, *A tight negative example for MMS fair allocations*,
  Web and Internet Economics (WINE 2021), Lecture Notes in Computer Science, Springer, 2022,
  355–372; numbering of arXiv:2104.04977v2 (the version read).
* S. Bouveret and M. Lemaître, *Characterizing conflicts in fair division of indivisible goods
  using a scale of criteria*, Autonomous Agents and Multi-Agent Systems 30(2) (2016), 259–290.
* D. Kurokawa, A. D. Procaccia and J. Wang, *Fair enough: Guaranteeing approximate maximin
  shares*, Journal of the ACM 65(2) (2018), Article 8.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace MathlibExt.GameTheory.FairDivision.Indivisible

universe u v

/-! ### Maximin shares -/

section MaximinShare

variable {ι : Type u} {γ : Type v} [Fintype γ] [DecidableEq ι]

-- The bundles of an allocation, over all agents, hold every good once.
private theorem sum_univ_bundleValue_eq_sum [Fintype ι] (w : ι → γ → ℝ) (i : ι) (A : γ → ι) :
    ∑ j, bundleValue w i (bundle A j) = ∑ g, w i g := by
  simp only [bundleValue, bundle]
  exact Finset.sum_fiberwise Finset.univ A (w i)

-- Relabeling the agents along a permutation permutes the bundles.
private theorem bundle_perm_comp (σ : Equiv.Perm ι) (B : γ → ι) (i : ι) :
    bundle (σ ∘ B) i = bundle B (σ.symm i) := by
  ext g
  simp only [bundle, mem_filter, mem_univ, true_and, Function.comp_apply]
  exact (Equiv.eq_symm_apply σ).symm

variable [Fintype ι] [Nonempty ι] [DecidableEq γ]

-- An allocation all of whose bundles agent `i` values at least `t` gives `t ≤` her maximin share.
private theorem le_maximinShare_of_forall_bundle (w : ι → γ → ℝ) (i : ι) (A : γ → ι) {t : ℝ}
    (h : ∀ j, t ≤ bundleValue w i (bundle A j)) : t ≤ maximinShare w i := by
  unfold maximinShare
  refine le_trans ?_ (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ A)))
  apply Finset.le_min'
  intro y hy
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
  exact h j

-- Some allocation gives every bundle at least agent `i`'s maximin share in her valuation.
private theorem exists_forall_bundle_ge_maximinShare (w : ι → γ → ℝ) (i : ι) :
    ∃ A : γ → ι, ∀ j, maximinShare w i ≤ bundleValue w i (bundle A j) := by
  have : Nonempty (γ → ι) := ⟨fun _ => Classical.choice inferInstance⟩
  unfold maximinShare
  obtain ⟨A, -, hA⟩ := Finset.mem_image.mp (Finset.max'_mem
    (Finset.univ.image fun A : γ → ι =>
      (Finset.univ.image fun j : ι => bundleValue w i (bundle A j)).min'
        (Finset.image_nonempty.mpr Finset.univ_nonempty))
    (Finset.image_nonempty.mpr Finset.univ_nonempty))
  refine ⟨A, fun j => ?_⟩
  rw [← hA]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

-- `n μ_i ≤ v_i(M)`, for `n` agents. `card_mul_maximinShare_le` of #25761 states exactly this
-- (and `maximinShare_le_sum_div_card` its divided form); it replaces this copy once it merges.
private theorem card_mul_maximinShare_le_sum (w : ι → γ → ℝ) (i : ι) :
    (Fintype.card ι : ℝ) * maximinShare w i ≤ ∑ g, w i g := by
  obtain ⟨A, hA⟩ := exists_forall_bundle_ge_maximinShare w i
  rw [← sum_univ_bundleValue_eq_sum w i A]
  have h := Finset.card_nsmul_le_sum Finset.univ (fun j => bundleValue w i (bundle A j))
    (maximinShare w i) (fun j _ => hA j)
  simpa [nsmul_eq_mul] using h

-- Agents with the same valuation have the same maximin share.
private theorem maximinShare_eq_of_eq (w : ι → γ → ℝ) {i j : ι} (h : w i = w j) :
    maximinShare w i = maximinShare w j := by
  have hb : ∀ B, bundleValue w i B = bundleValue w j B := fun B => by simp only [bundleValue, h]
  apply le_antisymm
  · obtain ⟨A, hA⟩ := exists_forall_bundle_ge_maximinShare w i
    exact le_maximinShare_of_forall_bundle w j A fun k => (hA k).trans_eq (hb _)
  · obtain ⟨A, hA⟩ := exists_forall_bundle_ge_maximinShare w j
    exact le_maximinShare_of_forall_bundle w i A fun k => (hA k).trans_eq (hb _).symm

-- Feige, Sapir and Tauber's Proposition 7: if all agents but `i₀` share one valuation, they take
-- the bundles of an allocation that gives each of them her maximin share, after `i₀` takes one
-- that she values most.
private theorem exists_forall_maximinShare_le_of_eq (w : ι → γ → ℝ) (i₀ : ι)
    (h : ∀ i j, i ≠ i₀ → j ≠ i₀ → w i = w j) :
    ∃ A : γ → ι, ∀ i, maximinShare w i ≤ value w A i := by
  obtain ⟨B, hB⟩ : ∃ B : γ → ι,
      ∀ i, i ≠ i₀ → ∀ j, maximinShare w i ≤ bundleValue w i (bundle B j) := by
    by_cases hex : ∃ i₁, i₁ ≠ i₀
    · obtain ⟨i₁, hi₁⟩ := hex
      obtain ⟨B, hB⟩ := exists_forall_bundle_ge_maximinShare w i₁
      refine ⟨B, fun i hi j => ?_⟩
      have hw := h i i₁ hi hi₁
      rw [maximinShare_eq_of_eq w hw]
      have hb : bundleValue w i (bundle B j) = bundleValue w i₁ (bundle B j) := by
        simp only [bundleValue, hw]
      rw [hb]
      exact hB j
    · simp only [not_exists, not_not] at hex
      exact ⟨fun _ => i₀, fun i hi => absurd (hex i) hi⟩
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image univ
    (fun j => bundleValue w i₀ (bundle B j)) univ_nonempty
  have hge : maximinShare w i₀ ≤ bundleValue w i₀ (bundle B j₀) := by
    have h1 := card_mul_maximinShare_le_sum w i₀
    rw [← sum_univ_bundleValue_eq_sum w i₀ B] at h1
    have h2 : ∑ j, bundleValue w i₀ (bundle B j) ≤
        Fintype.card ι * bundleValue w i₀ (bundle B j₀) := by
      have := Finset.sum_le_card_nsmul univ (fun j => bundleValue w i₀ (bundle B j)) _
        (fun j _ => hj₀ j (mem_univ j))
      simpa [nsmul_eq_mul] using this
    have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    exact le_of_mul_le_mul_left (h1.trans h2) hn
  refine ⟨Equiv.swap i₀ j₀ ∘ B, fun i => ?_⟩
  unfold value
  rw [bundle_perm_comp, Equiv.symm_swap]
  by_cases hi : i = i₀
  · rw [hi, Equiv.swap_apply_left]
    exact hge
  · exact hB i hi _

-- With at most two agents, all agents but one share one valuation.
private theorem exists_forall_maximinShare_le_of_card_le_two (w : ι → γ → ℝ)
    (hn : Fintype.card ι ≤ 2) : ∃ A : γ → ι, ∀ i, maximinShare w i ≤ value w A i := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine exists_forall_maximinShare_le_of_eq w i₀ fun i j hi hj => ?_
  have hij : i = j := by
    by_contra hij
    have h3 : ({i₀, i, j} : Finset ι).card = 3 :=
      Finset.card_eq_three.mpr ⟨i₀, i, j, Ne.symm hi, Ne.symm hj, hij, rfl⟩
    have := Finset.card_le_univ ({i₀, i, j} : Finset ι)
    omega
  rw [hij]

end MaximinShare

/-! ### Three agents and nine goods -/

-- The values of `nineGoodsValuation`, as natural numbers.
def nineGoodsValues : Fin 3 → Fin 9 → ℕ :=
  ![![1, 16, 23, 26, 4, 10, 12, 19, 9], ![1, 16, 22, 26, 4, 9, 13, 20, 9],
    ![1, 15, 23, 25, 4, 10, 13, 20, 9]]

/-- **Feige, Sapir and Tauber's instance of three agents and nine goods.** Arrange nine goods
$e_1, \dots, e_9$ in a $3 \times 3$ matrix, row by row, as the goods $0, \dots, 8$. Agent $0$, the
row agent, values the three rows at $(1, 16, 23)$, $(26, 4, 10)$ and $(12, 19, 9)$; agent $1$, the
column agent, at $(1, 16, 22)$, $(26, 4, 9)$ and $(13, 20, 9)$; and agent $2$, the unbalanced agent,
at $(1, 15, 23)$, $(25, 4, 10)$ and $(13, 20, 9)$.

Source: U. Feige, A. Sapir and L. Tauber, *A tight negative example for MMS fair allocations*,
Web and Internet Economics (WINE 2021), Lecture Notes in Computer Science, Springer, 2022,
355–372, Section 2, the instance of the proof of Theorem 1 (numbering of arXiv:2104.04977v2, the
version read). -/
noncomputable def nineGoodsValuation (i : Fin 3) (g : Fin 9) : ℝ := nineGoodsValues i g

-- Runs through the allocations of the goods `0, …, n - 1` to three agents, good by good, after the
-- agents have the values `a`, `b` and `c`, and checks that each gives some agent at most `t`.
private def allocationCheck (t : ℕ) : (n : ℕ) → (Fin 3 → Fin n → ℕ) → ℕ → ℕ → ℕ → Bool
  | 0, _, a, b, c => a ≤ t || b ≤ t || c ≤ t
  | n + 1, w, a, b, c =>
      allocationCheck t n (fun i g => w i g.succ) (a + w 0 0) b c &&
        allocationCheck t n (fun i g => w i g.succ) a (b + w 1 0) c &&
          allocationCheck t n (fun i g => w i g.succ) a b (c + w 2 0)

-- A passed check gives, for every allocation `A`, some agent at most `t`.
private theorem allocationCheck_sound (t : ℕ) (n : ℕ) :
    ∀ (w : Fin 3 → Fin n → ℕ) (a b c : ℕ) (A : Fin n → Fin 3),
      allocationCheck t n w a b c = true →
        a + ∑ g, (if A g = 0 then w 0 g else 0) ≤ t ∨
          b + ∑ g, (if A g = 1 then w 1 g else 0) ≤ t ∨
            c + ∑ g, (if A g = 2 then w 2 g else 0) ≤ t := by
  induction n with
  | zero =>
      intro w a b c A h
      simp only [allocationCheck, Bool.or_eq_true, decide_eq_true_eq] at h
      simpa [or_assoc] using h
  | succ n ih =>
      intro w a b c A h
      simp only [allocationCheck, Bool.and_eq_true] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      simp only [Fin.sum_univ_succ]
      have hA : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      rcases hA (A 0) with hA0 | hA0 | hA0
      · have := ih _ _ _ _ (fun g => A g.succ) h0
        simp only [hA0] at this ⊢
        simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] at this ⊢
        omega
      · have := ih _ _ _ _ (fun g => A g.succ) h1
        simp only [hA0] at this ⊢
        simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] at this ⊢
        omega
      · have := ih _ _ _ _ (fun g => A g.succ) h2
        simp only [hA0] at this ⊢
        simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] at this ⊢
        omega

-- Every allocation of the nine goods gives some agent at most `39`.
private theorem exists_sum_bundle_le_thirtyNine (A : Fin 9 → Fin 3) :
    ∃ i, ∑ g ∈ bundle A i, nineGoodsValues i g ≤ 39 := by
  have h := allocationCheck_sound 39 9 nineGoodsValues 0 0 0 A (by decide +kernel)
  simp only [zero_add] at h
  rcases h with h | h | h
  · exact ⟨0, by rw [bundle, Finset.sum_filter]; exact h⟩
  · exact ⟨1, by rw [bundle, Finset.sum_filter]; exact h⟩
  · exact ⟨2, by rw [bundle, Finset.sum_filter]; exact h⟩

-- Bundle values of `nineGoodsValuation`, as natural numbers.
private theorem bundleValue_nineGoodsValuation (i : Fin 3) (B : Finset (Fin 9)) :
    bundleValue nineGoodsValuation i B = ((∑ g ∈ B, nineGoodsValues i g : ℕ) : ℝ) := by
  simp [bundleValue, nineGoodsValuation]

-- Each agent's maximin partition: the rows, the columns, and `{e₂, e₄}`, `{e₃, e₅, e₇}`,
-- `{e₁, e₆, e₈, e₉}`.
private def nineGoodsPartition : Fin 3 → Fin 9 → Fin 3 :=
  ![![0, 0, 0, 1, 1, 1, 2, 2, 2], ![0, 1, 2, 0, 1, 2, 0, 1, 2], ![2, 0, 1, 0, 1, 2, 1, 2, 2]]

-- Each agent values every bundle of her maximin partition at `40`.
private theorem forall_sum_bundle_nineGoodsPartition :
    ∀ i j : Fin 3, ∑ g ∈ bundle (nineGoodsPartition i) j, nineGoodsValues i g = 40 := by
  decide

-- Each agent values all nine goods at `120`.
private theorem sum_nineGoodsValues : ∀ i : Fin 3, ∑ g, nineGoodsValues i g = 120 := by
  decide

-- Every agent's maximin share is `40`.
private theorem maximinShare_nineGoodsValuation (i : Fin 3) :
    maximinShare nineGoodsValuation i = 40 := by
  apply le_antisymm
  · have h := card_mul_maximinShare_le_sum nineGoodsValuation i
    have hs : ∑ g, nineGoodsValuation i g = 120 := by
      have := bundleValue_nineGoodsValuation i univ
      simp only [bundleValue, sum_nineGoodsValues] at this
      rw [this]
      norm_num
    rw [hs, Fintype.card_fin] at h
    push_cast at h
    linarith
  · refine le_maximinShare_of_forall_bundle nineGoodsValuation i (nineGoodsPartition i)
      fun j => ?_
    rw [bundleValue_nineGoodsValuation, forall_sum_bundle_nineGoodsPartition]
    norm_num

/-! ### Main results -/

/-- **A maximin share allocation exists when all agents but one share a valuation.** Let a nonempty
finite set of agents value the goods of a finite set additively, agent $i$ valuing each set $S$ of
goods at $v_i(S) = \sum_{g \in S} v_i(g)$ with real values $v_i(g)$, and let $\mu_i$ be her maximin
share: the maximum, over all allocations of the goods to the agents, of the smallest value $v_i(S)$
of a bundle $S$ of the allocation.
1. If there is an agent $i_0$ such that all other agents have the same valuation, then some
   allocation gives every agent $i$ at least $\mu_i$.
2. In particular, if there are at most two agents, then some allocation gives every agent $i$ at
   least $\mu_i$.

Source's version: Feige, Sapir and Tauber prove 1 for nonnegative additive valuations
(Proposition 7). Bouveret and Lemaître, with weights in $\mathbb{R}_+$, prove 1 as their
Proposition 13, and 2 by cut and choose as their Proposition 16. Derived here: 1 and 2 for real
values of any sign.

Source: U. Feige, A. Sapir and L. Tauber, *A tight negative example for MMS fair allocations*,
Web and Internet Economics (WINE 2021), Lecture Notes in Computer Science, Springer, 2022,
355–372, Section 1.3, Proposition 7 (numbering of arXiv:2104.04977v2, the version read);
S. Bouveret and M. Lemaître, *Characterizing conflicts in fair division of indivisible goods using
a scale of criteria*, Autonomous Agents and Multi-Agent Systems 30(2) (2016), 259–290,
Section 6.1.2, Proposition 13, and Section 6.2.1, Proposition 16 (numbering of the authors'
manuscript, the version read). -/
theorem exists_maximinShare_allocation_of_shared_valuation {ι : Type u} {γ : Type v} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ] (w : ι → γ → ℝ) :
    ((∃ i₀, ∀ i j, i ≠ i₀ → j ≠ i₀ → w i = w j) →
      ∃ A : γ → ι, ∀ i, maximinShare w i ≤ value w A i) ∧
    (Fintype.card ι ≤ 2 → ∃ A : γ → ι, ∀ i, maximinShare w i ≤ value w A i) :=
  ⟨fun ⟨i₀, h⟩ => exists_forall_maximinShare_le_of_eq w i₀ h,
    exists_forall_maximinShare_le_of_card_le_two w⟩

/-- **Three agents and nine goods with no maximin share allocation.** Let agent $i$ value each set
$S$ of goods additively, at $v_i(S) = \sum_{g \in S} v_i(g)$, and let $\mu_i$ be her maximin
share: the maximum, over all allocations of the goods to the agents, of the smallest value $v_i(S)$
of a bundle $S$ of the allocation. In Feige, Sapir and Tauber's instance of three agents and nine
goods:
1. every value is nonnegative;
2. every agent's maximin share is $40$;
3. every allocation gives some agent at most $39$, which is $\frac{39}{40}$ of her maximin share;
4. so every allocation gives some agent less than her maximin share.

Source's version: Feige, Sapir and Tauber give the instance, in which the maximin share of every
agent is $40$, in the proof of their Theorem 1, which states the fraction $\frac{39}{40}$.

Source: U. Feige, A. Sapir and L. Tauber, *A tight negative example for MMS fair allocations*,
Web and Internet Economics (WINE 2021), Lecture Notes in Computer Science, Springer, 2022,
355–372, Section 1.1, Theorem 1, and Section 2, its proof (numbering of arXiv:2104.04977v2, the
version read). -/
theorem maximinShare_allocation_not_exists_nineGoods :
    (∀ i g, 0 ≤ nineGoodsValuation i g) ∧
      (∀ i, maximinShare nineGoodsValuation i = 40) ∧
      (∀ A : Fin 9 → Fin 3, ∃ i, value nineGoodsValuation A i ≤ 39 ∧
        value nineGoodsValuation A i ≤ 39 / 40 * maximinShare nineGoodsValuation i) ∧
      (∀ A : Fin 9 → Fin 3, ∃ i,
        value nineGoodsValuation A i < maximinShare nineGoodsValuation i) := by
  have hle : ∀ A : Fin 9 → Fin 3, ∃ i, value nineGoodsValuation A i ≤ 39 := by
    intro A
    obtain ⟨i, hi⟩ := exists_sum_bundle_le_thirtyNine A
    refine ⟨i, ?_⟩
    rw [value, bundleValue_nineGoodsValuation]
    exact_mod_cast hi
  refine ⟨fun i g => Nat.cast_nonneg _, maximinShare_nineGoodsValuation, fun A => ?_, fun A => ?_⟩
  · obtain ⟨i, hi⟩ := hle A
    refine ⟨i, hi, ?_⟩
    rw [maximinShare_nineGoodsValuation]
    linarith
  · obtain ⟨i, hi⟩ := hle A
    refine ⟨i, ?_⟩
    rw [maximinShare_nineGoodsValuation]
    linarith

end MathlibExt.GameTheory.FairDivision.Indivisible
