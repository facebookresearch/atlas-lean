/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Loyalty rewards on recurring changes of provider -/

@[expose] public section
namespace MathlibExt.GameTheory.RenewalBountySpellCompression
open Finset

/-- **Net service value of a completed spell with one provider.** Over $k$ dates
the customer earns $r$ per date and receives the single bonus $b$ if the stay
reaches the tenure milestone $t$. A bonus is not repeated until the customer
leaves and returns for a new spell. Any signing credit is accounted for separately.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
payoffs. The loyalty terms and the periodic schedule are specified here. -/
def value (r b : ℝ) (t k : ℕ) := k * r + (if t≤k then b else 0)

/-- **Four milestone cycles and the two stay rates bound every periodic switching strategy.**
Use providers with per-date values $r,s$, single bonuses $b,c$ at positive tenure
milestones $L,M$, and total net signing credit $F$ per completed pair of spells.
The customer may stay forever or repeat any finite nonempty alternating sequence
with positive whole lengths. A per-date bound $Z$ is valid exactly when it bounds
the two stay rates and the four cycles with lengths in $\{1,L\}×\{1,M\}$. If
$Z$ strictly exceeds both stay rates, every attaining periodic strategy is made
entirely of attaining cycles of those four types, and any such mixture attains it.
No restriction on the signs of net rewards or signing credit is needed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, provides the payoff
comparison. The finite reduction and equality cases are derived here. -/
theorem bound (r s b c F Z : ℝ) (L M : ℕ) (lp : 0 < L) (mp : 0 < M) :
    let pay := fun i j => F + value r b L i + value s c M j
    let time := fun (i j : ℕ) => (i : ℝ) + j
    let four := fun i j => (i=1 ∨ i=L) ∧ (j=1 ∨ j=M)
    let tests := ∀ i j, four i j → pay i j≤Z * time i j
    let whole := ∀ (n : ℕ), 0<n → ∀ i j : Fin n → ℕ, (∀ k, 0 < i k ∧ 0 < j k) →
      (∑ k, pay (i k) (j k))≤Z*∑ k, time (i k) (j k)
    ((r≤Z ∧ s≤Z ∧ whole) ↔ r≤Z ∧ s≤Z ∧ tests) ∧
      (r<Z → s<Z → tests → ∀ (n : ℕ), 0<n → ∀ i j : Fin n → ℕ, (∀ k, 0 < i k ∧ 0 < j k) →
        ((∑ k, pay (i k) (j k))=Z*∑ k, time (i k) (j k) ↔
          ∀ k, four (i k) (j k) ∧ pay (i k) (j k)=Z * time (i k) (j k))) := by
  classical
  intro pay time four loc whole
  let cut := fun t k : ℕ => if t≤k then t else 1
  have fit t k (tp : 0<t) (kp : 0<k) : (cut t k=1 ∨ cut t k=t) ∧ cut t k≤k ∧
      (t≤cut t k ↔ t≤k) := by dsimp [cut]; split_ifs <;> omega
  have split r b t k (tp : 0<t) (kp : 0<k) :
      value r b t k=value r b t (cut t k) + ((k : ℝ) - cut t k) * r := by
    simp only [value, (fit t k tp kp).2.2]; ring
  have single (rr : r≤Z) (ss : s≤Z) (bound : loc) i j (ip : 0 < i) (jp : 0 < j) :
      pay i j≤Z * time i j ∧ ((r<Z ∧ s<Z) → pay i j=Z * time i j → four i j) := by
    let x := cut L i; let y := cut M j
    have good : four x y := ⟨(fit L i lp ip).1, (fit M j mp jp).1⟩
    have start := bound x y good
    have ix : (x : ℝ) ≤ i := by exact_mod_cast (fit L i lp ip).2.1
    have jy : (y : ℝ) ≤ j := by exact_mod_cast (fit M j mp jp).2.1
    have delta : pay i j=pay x y + ((i : ℝ) - x) * r + ((j : ℝ) - y) * s := by
      dsimp only [pay]; rw [split r b L i lp ip, split s c M j mp jp]; dsimp only [x, y]; ring
    dsimp only [time] at start ⊢
    have d := mul_nonneg (sub_nonneg.mpr ix) (sub_nonneg.mpr rr)
    have e := mul_nonneg (sub_nonneg.mpr jy) (sub_nonneg.mpr ss)
    refine ⟨by nlinarith only [start, delta, d, e], ?_⟩; rintro ⟨dr, ds⟩ ex
    have X : i=x := by
      by_contra ne; have strict : (x : ℝ) < i := lt_of_le_of_ne ix (by exact_mod_cast Ne.symm ne)
      nlinarith only [start, delta, e, ex, mul_pos (sub_pos.mpr strict) (sub_pos.mpr dr)]
    have Y : j=y := by
      by_contra ne; have strict : (y : ℝ) < j := lt_of_le_of_ne jy (by exact_mod_cast Ne.symm ne)
      nlinarith only [start, delta, d, ex, mul_pos (sub_pos.mpr strict) (sub_pos.mpr ds)]
    rwa [X, Y]
  constructor
  · constructor
    · rintro ⟨rr, ss, all⟩; refine ⟨rr, ss, ?_⟩; intro i j ⟨fi, fj⟩
      have ip : 0 < i := by rcases fi with e|e <;> omega
      have jp : 0 < j := by rcases fj with e|e <;> omega
      simpa using all 1 (by decide) (fun _ => i) (fun _ => j) (fun _ => ⟨ip, jp⟩)
    · rintro ⟨rr, ss, h⟩; refine ⟨rr, ss, ?_⟩; intro n _ i j pos; rw [mul_sum]
      exact sum_le_sum (fun k _ => (single rr ss h _ _ (pos k).1 (pos k).2).1)
  · intro rr ss h n _ i j pos; rw [mul_sum]; constructor
    · intro eq; have pt k := single rr.le ss.le h _ _ (pos k).1 (pos k).2
      have z : (∑ k, (Z * time (i k) (j k) - pay (i k) (j k)))=0 := by
        rw [sum_sub_distrib, eq, sub_self]
      intro k; have e := (sum_eq_zero_iff_of_nonneg (s := univ)
        (fun j _ => sub_nonneg.mpr (pt j).1)).1 z k (mem_univ _)
      have hit := (sub_eq_zero.mp e).symm; exact ⟨(pt k).2 ⟨rr, ss⟩ hit, hit⟩
    · intro eq; exact sum_congr rfl (fun k _ => (eq k).2)

end MathlibExt.GameTheory.RenewalBountySpellCompression
