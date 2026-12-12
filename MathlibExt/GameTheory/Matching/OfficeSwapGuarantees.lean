/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Choosing closing guarantees for a unanimous office exchange -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.OfficeSwapGuarantees
open Finset Real

/-- **Expected exchange value after purchasing a subset of consent guarantees.** The
fixed exchange settles only if every required participant consents. Closings are
independent. Without a guarantee participant $i$ closes with probability $e^{-a_i}$,
where $a_i>0$; after purchase the probability is one. Let $V>0$ be the expected exchange
benefit with no guarantees, already including all closing probabilities. A set $S$
multiplies that benefit by $e^{\sum_{i∈S}a_i}$ and incurs the additive prices $c_i$.
The holder buys a guarantee, not the right to rearrange the office allocation.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.15, p. 192, discusses reallocating
currently occupied offices. The all-consent settlement and guarantees are defined here. -/
def net {I : Type*} (V : ℝ) (a c : I → ℝ) (S : Finset I) :=
  V * exp (∑ i ∈ S, a i)-∑ i ∈ S, c i

/-- **All best guarantee purchases occur at strict price-to-log-gain cutoffs.** For a
finite eligible set and positive log gains, write $G$ for a selected roster's gross
expected benefit. At any optimum a selected participant has $c_i/a_i<G$ and an omitted
one has $G<c_i/a_i$. Thus even participants tied in this ratio are never split at an
optimum. The empty roster together with sets containing everyone up to a named ratio
suffices to find the global maximum. In particular, comparison against just those sets
is necessary and sufficient for any eligible roster to attain the optimum. The local
cutoff condition by itself is not claimed sufficient. The inequalities allow arbitrary
posted costs (in particular nonnegative guarantee prices).

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.15, p. 192, concerns office
exchange. The guarantee-purchase characterization is derived here. -/
theorem cutoff {I : Type*} [DecidableEq I] (pool : Finset I) (V : ℝ) (a c : I → ℝ)
    (value : 0 < V) (gain : ∀ i ∈ pool, 0 < a i) :
    let gross := fun S : Finset I => V * exp (∑ i ∈ S, a i)
    let ratio := fun i => c i / a i
    let groupAt := fun i => pool.filter fun j => ratio j ≤ ratio i
    let candidates := insert ∅ (pool.image groupAt)
    let best := fun S => S ⊆ pool ∧ ∀ T ⊆ pool, net V a c T ≤ net V a c S
    (∀ S, best S → (∀ i ∈ S, ratio i < gross S) ∧ (∀ i ∈ pool, i ∉ S → gross S < ratio i) ∧
      S ∈ candidates) ∧ (∃ S ∈ candidates, best S) ∧
      ∀ S ⊆ pool, best S ↔ ∀ T ∈ candidates, net V a c T ≤ net V a c S := by
  classical
  intro gross ratio groupAt candidates best
  have gp S : 0 < gross S := mul_pos value (exp_pos _)
  have threshold S (ok : best S) : (∀ i ∈ S, ratio i < gross S) ∧
      (∀ i ∈ pool, i ∉ S → gross S < ratio i) := by
    constructor
    · intro i hi; have ai := gain i (ok.1 hi)
      have cmp := ok.2 (S.erase i) ((erase_subset ..).trans ok.1)
      have ee : gross (S.erase i)=gross S * exp (-a i) := by
        dsimp only [gross]; rw [sum_erase_eq_sub hi, mul_assoc,← exp_add]; congr 2
      have bill := sum_erase_eq_sub (s := S) (f := c) hi
      change gross (S.erase i) - _ ≤ gross S - _ at cmp; rw [ee, bill] at cmp
      have gap : 1 - a i < exp (-a i) := by
        linarith only [Real.add_one_lt_exp (neg_ne_zero.mpr ai.ne')]
      apply (div_lt_iff₀ ai).2
      linarith only [cmp, mul_lt_mul_of_pos_left gap (gp S)]
    · intro i hi out; have ai := gain i hi; have cmp := ok.2 (insert i S) (insert_subset hi ok.1)
      have ee : gross (insert i S)=gross S * exp (a i) := by
        dsimp only [gross]; rw [sum_insert out, exp_add]; ring
      change gross (insert i S) - (∑ j ∈ insert i S, c j) ≤ gross S - _ at cmp
      rw [ee, sum_insert out] at cmp; apply (lt_div_iff₀ ai).2
      linarith only [cmp, mul_lt_mul_of_pos_left (Real.add_one_lt_exp ai.ne') (gp S)]
  have candidate S (ok : best S) : S ∈ candidates := by
    rcases S.eq_empty_or_nonempty with empty|ne
    · exact mem_insert.mpr (Or.inl empty)
    · obtain ⟨i, si, mx⟩ := exists_max_image S ratio ne
      have eq : S=groupAt i := by
        ext j; constructor
        · intro h; exact mem_filter.mpr ⟨ok.1 h, mx j h⟩
        · intro h; obtain ⟨jpool, le⟩ := mem_filter.mp h; by_contra no
          exact (not_lt_of_ge le) (((threshold S ok).1 i si).trans ((threshold S ok).2 j jpool no))
      exact mem_insert_of_mem (mem_image.mpr ⟨i, ok.1 si, eq.symm⟩)
  obtain ⟨A, mem, top⟩ := exists_max_image pool.powerset (net V a c)
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  have opt : best A := ⟨mem_powerset.mp mem, fun T sub => top T (mem_powerset.mpr sub)⟩
  refine ⟨fun S ok => ⟨(threshold S ok).1, (threshold S ok).2, candidate S ok⟩,
    ⟨A, candidate A opt, opt⟩, ?_⟩
  intro S sub; constructor
  · intro ok T ht; apply ok.2; rcases mem_insert.mp ht with empty|hit
    · rw [empty]; exact empty_subset _
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hit; exact filter_subset ..
  · intro h; exact ⟨sub, fun T ht => (opt.2 T ht).trans (h A (candidate A opt))⟩

end MathlibExt.GameTheory.OfficeSwapGuarantees
