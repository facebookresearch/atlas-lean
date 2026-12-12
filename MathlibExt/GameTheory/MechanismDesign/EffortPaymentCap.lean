/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # A sharp limited-liability ceiling for effort incentives -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.EffortPaymentCap
open Finset

/-- **A binary-outcome effort contract.** The target action succeeds with probability $p$.
Alternative $i$ succeeds with probability $q_i$ and, before wages, is more attractive by
$g_i$ (the target cost minus the alternative cost). The same failure and success payments
$x,y$ apply to all actions. Both must lie between zero and the ceiling $B$. The target is
weakly optimal if $(p-q_i)(y-x)≥g_i$ for every alternative, and participation requires its
expected wage to be at least $K$. All action comparisons use expected money linearly.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, uses unilateral payoff
comparisons. The binary contract with participation and payment limits is defined here. -/
def Fits {I : Type*} (p : ℝ) (q g : I → ℝ) (K B x y : ℝ) :=
  x ∈ Set.Icc 0 B ∧ y ∈ Set.Icc 0 B ∧ K ≤ x + p * (y - x) ∧ ∀ i, g i ≤ (p - q i) * (y - x)

/-- **Least payment ceiling for inducing a target action.** Assume finite alternatives
with success probabilities both below and above the target probability $p∈[0,1]$. Let
$L$ be the largest $g_i/(p-q_i)$ over lower probabilities and $U$ the smallest such ratio
over higher probabilities. A contract exists only if $L≤U$ and no equally successful
alternative is strictly cheaper. Under these conditions put $t=\max(L,\min(0,U))$ and
$f=\max(0,-t,K-pt)$. The exact least ceiling is $f+\max(0,t)$, attained by failure and
success wages $f,f+t$. In particular a negative success bonus can be necessary; enforcing
a nonnegative bonus instead would discard some feasible contracts. Participation and all
incentive inequalities may bind at equality.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares a chosen
action to its alternatives. The implementability test and minimum wage ceiling are proved here. -/
theorem least {I : Type*} [Fintype I] (p K : ℝ) (q g : I → ℝ) (pr : p ∈ Set.Icc 0 1)
    (lo : ∃ i, q i < p) (hi : ∃ i, p < q i) :
    let a := univ.filter fun i => q i < p; let b := univ.filter fun i => p < q i
    let rate := fun i => g i / (p - q i)
    let L := a.sup' (by simpa [a, Finset.filter_nonempty_iff] using lo) rate
    let U := b.inf' (by simpa [b, Finset.filter_nonempty_iff] using hi) rate
    let t := max L (min 0 U); let floor := fun z => max (max 0 (-z)) (K - p * z)
    let cap := fun z => floor z + max 0 z
    (∀ B, (∃ x y, Fits p q g K B x y) ↔ L ≤ U ∧ (∀ i, q i=p → g i ≤ 0) ∧ cap t ≤ B) ∧
      (L ≤ U → (∀ i, q i=p → g i ≤ 0) → Fits p q g K (cap t) (floor t) (floor t + t)) := by
  classical
  intro a b rate L U t floor cap
  have interval z : (∀ i, g i ≤ (p - q i) * z) ↔ L ≤ z ∧ z ≤ U ∧ ∀ i, q i=p → g i ≤ 0 := by
    constructor
    · intro h; refine ⟨Finset.sup'_le _ _ ?_, Finset.le_inf' _ _ ?_, ?_⟩
      · intro i mem; exact (div_le_iff₀ (sub_pos.mpr (mem_filter.mp mem).2)).2 (by linarith [h i])
      · intro i mem
        exact (le_div_iff_of_neg (sub_neg.mpr (mem_filter.mp mem).2)).2 (by linarith [h i])
      · rintro i eq; simpa [eq] using h i
    · rintro ⟨low, high, equal⟩ i; rcases lt_trichotomy (q i) p with sm|eq|lg
      · have le : rate i ≤ L := le_sup' rate (mem_filter.mpr ⟨mem_univ _, sm⟩)
        have := (div_le_iff₀ (sub_pos.mpr sm)).1 (le.trans low); linarith
      · simpa [eq] using equal i eq
      · have le : U ≤ rate i := inf'_le rate (mem_filter.mpr ⟨mem_univ _, lg⟩)
        have := (le_div_iff_of_neg (sub_neg.mpr lg)).1 (high.trans le); linarith
  have att B (lu : L ≤ U) (eq : ∀ i, q i=p → g i ≤ 0) (budget : cap t ≤ B) :
      Fits p q g K B (floor t) (floor t + t) := by
    have low : L ≤ t := le_max_left ..
    have high : t ≤ U := max_le lu (min_le_right ..)
    have f0 : 0 ≤ floor t := (le_max_left ..).trans (le_max_left ..)
    have ft : -t ≤ floor t := (le_max_right ..).trans (le_max_left ..)
    have fk : K - p * t ≤ floor t := le_max_right ..
    have z : floor t + t - floor t=t := by ring
    dsimp [cap] at budget; refine ⟨⟨f0, ?_⟩,⟨by linarith, ?_⟩, ?_, ?_⟩
    · linarith [le_max_left (0 : ℝ) t]
    · linarith [le_max_right (0 : ℝ) t]
    · rw [z]; linarith
    · rw [z]; exact (interval t).2 ⟨low, high, eq⟩
  refine ⟨?_, fun lu eq => att _ lu eq le_rfl⟩; intro B; constructor
  · rintro ⟨x, y,⟨nx, xb⟩,⟨ny, yb⟩, part, ic⟩; obtain ⟨low, high, eq⟩ := (interval _).1 ic
    refine ⟨low.trans high, eq, ?_⟩
    dsimp only [cap, floor, t]; rcases le_total 0 L with l|l
    · rw [max_eq_left ((min_le_left ..).trans l), max_eq_right l,
        max_eq_left (by linarith : -L ≤ 0)]
      have h := mul_nonneg (sub_nonneg.mpr pr.2) (sub_nonneg.mpr low)
      rcases le_total 0 (K - p * L) with e|e
      · rw [max_eq_right e]; linarith
      · rw [max_eq_left e]; linarith
    · rcases le_total 0 U with u|u
      · rw [min_eq_left u, max_eq_right l]
        simp only [neg_zero, max_self, mul_zero, sub_zero, add_zero]
        have wage : K ≤ B := by
          have i := mul_nonneg (sub_nonneg.mpr pr.2) (sub_nonneg.mpr xb)
          have j := mul_nonneg pr.1 (sub_nonneg.mpr yb); linarith
        exact max_le (nx.trans xb) wage
      · rw [min_eq_right u, max_eq_right (low.trans high), max_eq_left u, add_zero,
          max_eq_right (neg_nonneg.mpr u)]
        have hx : -U ≤ B := by linarith
        have hy : K - p * U ≤ B := by linarith [mul_nonneg pr.1 (sub_nonneg.mpr high)]
        exact max_le hx hy
  · rintro ⟨lu, eq, bc⟩; exact ⟨_, _, att B lu eq bc⟩

end MathlibExt.GameTheory.EffortPaymentCap
