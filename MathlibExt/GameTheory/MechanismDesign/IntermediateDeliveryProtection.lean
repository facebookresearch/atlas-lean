/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Filing a delivery-price claim before the last quote arrives -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.IntermediateDeliveryProtection

/-- **Regret from the exercise policy of a one-use price guarantee.** A buyer can
claim one markdown, either $x$ at the intermediate date or $y$ at delivery. Both
markdowns lie between zero and one. The probability $p$ of filing immediately
may depend on the first but not the final quote. Compare the expected payment
with what would have been received if both quotes were known before filing.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, describes randomized
choices. The one-use filing rule and comparison with hindsight are specified here. -/
def regret (x y p : ℝ) := max x y - (p * x + (1 - p) * y)

/-- **No finite menu of filing probabilities attains the best delivery-price guarantee.**
For any two markdowns in the unit interval the sharp worst regret is one quarter:
file with probability equal to the first markdown. Every policy achieving that
bound uses infinitely many distinct probabilities. Nevertheless for each positive
integer $N$ there is a policy with at most $N+1$ levels, all multiples of $1/N$,
whose worst regret is at most $1/4+1/N$. The benchmarks are for all price pairs,
without a stochastic or independence assumption about the two markdowns.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, concerns randomization.
The guarantee and the distinction between finite and unrestricted filing rules are derived here. -/
theorem filing :
    let I := Set.Icc (0 : ℝ) 1
    let safe := fun (p : ℝ → ℝ) (e : ℝ) => ∀ x ∈ I, p x ∈ I ∧ ∀ y ∈ I, regret x y (p x)≤e
    safe id (1 / 4) ∧ (∀ p e, safe p e → 1 / 4≤e) ∧
      (∀ p, safe p (1 / 4) → ∀ S : Finset ℝ,∃ x ∈ I, p x ∉ S) ∧
        ∀ N : ℕ, 0<N → ∃ p, safe p (1 / 4 + 1 / (N : ℝ)) ∧
          ∀ x ∈ I,∃ k : ℕ, k≤N ∧ p x=k / (N : ℝ) := by
  classical
  intro I safe
  have zero : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩; have one : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have half : (1 / 2 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have best : safe id (1 / 4) := by
    intro x hx; refine ⟨hx, ?_⟩; intro y hy; dsimp [regret]; rcases le_total x y with l|r
    · rw [max_eq_right l]
      nlinarith only [sq_nonneg (x - 1 / 2), mul_nonneg hx.1 (sub_nonneg.mpr hy.2)]
    · rw [max_eq_left r]
      nlinarith only [sq_nonneg (x - 1 / 2), mul_nonneg hy.1 (sub_nonneg.mpr hx.2)]
  refine ⟨best, ?_, ?_, ?_⟩
  · intro p e ok; have l := (ok _ half).2 0 zero; have r := (ok _ half).2 1 one
    norm_num [regret] at l r; linarith
  · intro p ok S; by_contra! inc
    have force m (ml : 0≤m) (mu : m<1 / 2) : ∃ x ∈ I, m<p x ∧ p x<1 / 2 := by
      let x := 3 / 8 + m / 4; have xl : 0≤x := by dsimp [x]; linarith
      have xu : x<1 / 2 := by dsimp [x]; linarith
      have hi : x≤1 := by linarith
      have l := (ok x ⟨xl, hi⟩).2 0 zero; have r := (ok x ⟨xl, hi⟩).2 1 one
      dsimp [regret] at l r; rw [max_eq_left xl] at l; rw [max_eq_right hi] at r
      refine ⟨x,⟨xl, hi⟩, ?_, ?_⟩
      · by_contra! bad; have g := mul_nonneg xl (sub_nonneg.mpr bad)
        dsimp [x] at g l; nlinarith only [g, l, mul_pos (sub_pos.mpr mu) (show 0<1 + m by linarith)]
      · by_contra! bad; nlinarith only [r, mul_nonneg (sub_nonneg.mpr bad) (sub_nonneg.mpr hi), xu]
    let R := S.filter (fun z => 0≤z ∧ z<1 / 2)
    obtain ⟨x, hx, px, lo⟩ := force 0 le_rfl (by norm_num)
    have ne : R.Nonempty := ⟨p x, Finset.mem_filter.mpr ⟨inc x hx, px.le, lo⟩⟩
    have hm := (Finset.mem_filter.mp (R.max'_mem ne)).2
    obtain ⟨y, hy, above, below⟩ := force _ hm.1 hm.2
    exact above.not_ge (R.le_max' _ (Finset.mem_filter.mpr ⟨inc y hy, (ok y hy).1.1, below⟩))
  · intro N hn; have pos : (0 : ℝ)<N := by exact_mod_cast hn
    let k := fun x : ℝ => ⌊(N : ℝ) * x⌋₊; let p := fun x => (k x : ℝ) / (N : ℝ)
    have approx x (hx : x ∈ I) : p x≤x ∧ x - p x≤1 / (N : ℝ) := by
      have a := Nat.floor_le (mul_nonneg pos.le hx.1); have b := Nat.lt_floor_add_one ((N : ℝ) * x)
      have pk : p x * (N : ℝ)=k x := div_mul_cancel₀ _ pos.ne'; change (k x : ℝ)≤_ at a
      change _<(k x : ℝ) + 1 at b
      refine ⟨(div_le_iff₀ pos).2 (by linarith only [a]), (le_div_iff₀ pos).2 ?_⟩
      nlinarith only [b, pk]
    refine ⟨p, ?_, ?_⟩
    · intro x hx; obtain ⟨lo, hi⟩ := approx x hx
      refine ⟨⟨div_nonneg (Nat.cast_nonneg _) pos.le, lo.trans hx.2⟩, ?_⟩; intro y hy
      have org := (best x hx).2 y hy; dsimp only [id, regret] at org ⊢
      nlinarith only [org, hi, mul_nonneg (sub_nonneg.mpr lo)
        (show 0≤1 - x + y by linarith [hx.2, hy.1])]
    · intro x hx; refine ⟨k x, ?_, rfl⟩; apply (Nat.cast_le (α := ℝ)).mp
      exact (Nat.floor_le (mul_nonneg pos.le hx.1)).trans
        (by nlinarith [mul_le_mul_of_nonneg_left hx.2 pos.le])

end MathlibExt.GameTheory.IntermediateDeliveryProtection
