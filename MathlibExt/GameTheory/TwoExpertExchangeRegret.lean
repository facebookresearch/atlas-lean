/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Regret after a limited number of exchanges in a two-expert schedule -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TwoExpertExchangeRegret

open Finset

/-- **Regret for a schedule with two experts.** At each round $i$, losses $a_i,b_i$ are
known for the hindsight calculation. Use the second expert on the set $S$ of rounds and
the first otherwise. Regret is the realized loss minus the smaller of the two cumulative
expert losses. Regret may be negative. An exchange drops a round from $S$ and adds one
from outside it, so the total number of uses of each expert is preserved.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 18.3.4, p. 317, defines regret against
a fixed action. This two-expert schedule specialization is defined here. -/
def regret {I : Type*} [Fintype I] [DecidableEq I] (a b : I → ℝ) (S : Finset I) :=
  (∑ i, if i ∈ S then b i else a i) - min (∑ i, a i) (∑ i, b i)

/-- **Exact regret reduction from exchanges.** If the removed rounds $R$ belong to $S$
and the added rounds $T$ lie outside $S$, the reduction is the sum of the loss differences
$b_i-a_i$ on $R$ minus their sum on $T$. The two parts of a cardinality-preserving change
can be paired in any order, with no change to its total gain.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 18.3.4, p. 317, gives the comparator
loss convention. The exchange identity is proved here. -/
theorem savings {I : Type*} [Fintype I] [DecidableEq I] (a b : I → ℝ) (S R T : Finset I)
    (inside : R ⊆ S) (outside : T ⊆ Sᶜ) :
    regret a b S - regret a b ((S \ R) ∪ T) = (∑ i ∈ R, (b i - a i))-∑ i ∈ T, (b i - a i) := by
  have repr (U : Finset I) : (∑ i ∈ U, (b i - a i)) = ∑ i, if i ∈ U then b i - a i else 0 := by
    rw [← sum_filter]; simp
  dsimp [regret]; rw [sub_sub_sub_cancel_right, repr, repr,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  by_cases r : i ∈ R <;> by_cases t : i ∈ T <;> by_cases s : i ∈ S <;>
    simp_all [Finset.subset_iff, Finset.mem_compl]

private theorem cut {I : Type*} (V U : Finset I) (g : I → ℝ) (h : U ⊆ V) :
    (∑ i ∈ U, g i) ≤ ∑ i ∈ V, max 0 (g i) :=
  (sum_le_sum (fun i _ => le_max_right 0 (g i))).trans
    (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => le_max_left ..))

private theorem tight {I : Type*} (V U : Finset I) (g : I → ℝ) (h : U ⊆ V)
    (selected : ∀ i ∈ U, 0 ≤ g i) (rest : ∀ i ∈ V, i ∉ U → g i ≤ 0) :
    (∑ i ∈ U, g i) = ∑ i ∈ V, max 0 (g i) := by
  calc
    _ = ∑ i ∈ U, max 0 (g i) := sum_congr rfl fun i hi => (max_eq_right (selected i hi)).symm
    _ = _ := sum_subset h fun i hv no => max_eq_left (rest i hv no)

/-- **Sharp threshold certificate with a swap budget.** At most $k$ exchanges are permitted.
Let $d_i=b_i-a_i$ and choose thresholds $u≥v$. The savings cannot exceed the sum over
originally selected rounds of $\max(0,d_i-u)$, plus the sum over other rounds of
$\max(0,v-d_i)$, plus $k(u-v)$. A proposed exchange attains this bound if it removes all
gaps strictly above $u$ in the selected group and none below $u$, adds all gaps strictly
below $v$ outside and none above $v$, and either uses all $k$ exchanges or has $u=v$.
Ties at either threshold may be settled in any way respecting the common exchange count.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 18.3.4, p. 317, compares with a single
fixed expert. The constrained exchange certificate is proved here. -/
theorem certificate {I : Type*} [Fintype I] [DecidableEq I] (a b : I → ℝ) (S : Finset I)
    (k : ℕ) (u v : ℝ) (ord : v ≤ u) : let d := fun i => b i - a i
    let B := (∑ i ∈ S, max 0 (d i - u)) + (∑ i ∈ Sᶜ, max 0 (v - d i)) + k * (u - v)
    ∀ R T : Finset I, R ⊆ S → T ⊆ Sᶜ → R.card = T.card → R.card ≤ k →
      let gain := regret a b S - regret a b ((S \ R) ∪ T)
      gain ≤ B ∧ ((∀ i ∈ S, (i ∈ R → u ≤ d i) ∧ (i ∉ R → d i ≤ u)) →
        (∀ i ∈ Sᶜ, (i ∈ T → d i ≤ v) ∧ (i ∉ T → v ≤ d i)) → (R.card=k ∨ u=v) → gain=B) := by
  intro d B R T r t eq cap gain
  let f := fun i => d i - u; let g := fun i => v - d i
  have decomp : gain = (∑ i ∈ R, f i) + (∑ i ∈ T, g i) + (R.card : ℝ) * (u - v) := by
    dsimp only [gain]; rw [savings a b S R T r t]
    change (∑ i ∈ R, d i) - (∑ i ∈ T, d i) = _
    have U : (∑ i ∈ R, f i) = (∑ i ∈ R, d i) - R.card * u := by
      dsimp only [f]; rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    have V : (∑ i ∈ T, g i) = T.card * v-∑ i ∈ T, d i := by
      dsimp only [g]; rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [U, V,← eq]; ring
  rw [decomp]; dsimp only [B]
  refine ⟨by linarith [cut S R f r, cut Sᶜ T g t,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap : (R.card : ℝ) ≤ k) (sub_nonneg.mpr ord)], ?_⟩
  intro high low sat
  have h := tight S R f r (fun i hi => sub_nonneg.mpr ((high i (r hi)).1 hi))
    (fun i hs no => sub_nonpos.mpr ((high i hs).2 no))
  have l := tight Sᶜ T g t (fun i hi => sub_nonneg.mpr ((low i (t hi)).1 hi))
    (fun i hs no => sub_nonpos.mpr ((low i hs).2 no))
  rw [h, l]; dsimp only [f, g]; rcases sat with z|rfl
  · rw [z]
  · simp

end MathlibExt.GameTheory.TwoExpertExchangeRegret
