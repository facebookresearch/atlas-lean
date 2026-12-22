/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Public tariff draws and the granularity of an access requirement -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TwoPartUsageCliff
open Finset

/-- **Receipts from a common tariff with an access fee and metered usage.** At price
$p$, a customer with intercept $v$ uses $q=\max(0,v-p)$ and subscribes when the fee
$F$ does not exceed $q^2/2$. Ties are resolved by acceptance. The access policy for
the low customer is decided separately on each publicly observed lottery outcome.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares payoff
choices. The finite public tariff device and access obligation are defined here. -/
def cash (v p F : ℝ) := let q := max 0 (v - p); if F≤q ^ 2 / 2 then F + p * q else 0

/-- **Adding public tariff draws can lower receipts for arbitrarily many successive sizes.**
Two customers have demand intercepts one and three halves. Take as input the two
conditional revenue benchmarks, including their equality tariffs: seventeen sixteenths
with the low customer admitted, eighteen sixteenths otherwise. Fix $m\ge2$. On $n$ equiprobable
public draws the low customer may be excluded at most a fraction $1/m$ of the time.
The exact optimum and every attaining schedule are determined. At sizes from $m$ up
to $2m-1$ only one exclusion fits: adding outcomes strictly lowers the optimal receipt
at each step. At $2m$ the initial optimum is restored, with two exclusions instead.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns unilateral
choices. The conditional tariff optima are inputs; the discrete policy comparison is new here. -/
theorem schedules (m : ℕ) (many : 2 ≤ m) :
    let U : ℝ × ℝ := (1 / 4, 9 / 32); let E : ℝ × ℝ := (0, 9 / 8)
    let admits := fun q : ℝ × ℝ => decide (q.2≤(max 0 (1 - q.1)) ^ 2 / 2)
    let R := fun q : ℝ × ℝ => 16 * (cash 1 q.1 q.2 + cash (3 / 2) q.1 q.2)
    let limit := fun q => if admits q then (17 : ℝ) else 18
    let best := fun q => if admits q then U else E
    let V := fun n : ℕ => 17 + ((n / m : ℕ) : ℝ) / n
    (∀ q : ℝ × ℝ, 0≤q.1 → 0≤q.2 → R q≤limit q ∧ (R q=limit q ↔ q=best q)) →
      (∀ n : ℕ, m≤n →
        let excluded := fun f : Fin n → ℝ × ℝ => univ.filter (fun i => !(admits (f i)))
        let ok := fun f => (∀ i, 0≤(f i).1 ∧ 0≤(f i).2) ∧ (excluded f).card * m≤n
        let avg := fun f => (∑ i, R (f i)) / (n : ℝ)
        IsGreatest {v | ∃ f, ok f ∧ avg f=v} (V n) ∧
          ∀ f, ok f → (avg f=V n ↔ (excluded f).card=n / m ∧ ∀ i, f i=best (f i))) ∧
        V (2 * m)=V m ∧ ∀ n, m≤n → n + 1<2 * m → V (n + 1)<V n := by
  intro U E admits R limit best V static
  have mp : 0<m := by omega
  have au : admits U=true := by norm_num [admits, U]
  have ae : admits E=false := by norm_num [admits, E]
  have bu : best U=U := by simp [best, au]
  have be : best E=E := by simp [best, ae]
  refine ⟨?_, ?_, ?_⟩
  · intro n mn excluded ok avg; have pn : 0<n := by omega
    have pos : (0 : ℝ)<n := by exact_mod_cast pn
    have bound f (legal : ok f) : avg f≤V n ∧
        (avg f=V n ↔ (excluded f).card=n / m ∧ ∀ i, f i=best (f i)) := by
      have num := (Nat.le_div_iff_mul_le mp).2 legal.2
      have count : ((excluded f).card : ℝ)≤(n / m : ℕ) := by exact_mod_cast num
      have id : (∑ i, limit (f i))=17 * (n : ℝ) + (excluded f).card := by
        have term i : limit (f i)=17 + (if !(admits (f i)) then 1 else 0) := by
          dsimp [limit]; cases admits (f i) <;> norm_num
        simp only [term, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp [excluded, sum_boole]; ring
      have point i := static (f i) (legal.1 i).1 (legal.1 i).2
      have gap i : 0≤limit (f i) - R (f i) := sub_nonneg.mpr (point i).1
      have total := sum_nonneg (s := univ) (fun i _ => gap i)
      have value : V n * (n : ℝ)=17 * n + (n / m : ℕ) := by
        dsimp [V]; rw [add_mul, div_mul_cancel₀ _ pos.ne']
      have actual : avg f * (n : ℝ)=∑ i, R (f i) := div_mul_cancel₀ _ pos.ne'
      rw [sum_sub_distrib, id] at total
      refine ⟨(div_le_iff₀ pos).2 ?_, ?_⟩
      · linarith only [total, count, actual, value]
      · constructor
        · intro eq; rw [eq, value] at actual
          have same : ((excluded f).card : ℝ)=(n / m : ℕ) := by linarith only [actual, total, count]
          refine ⟨by exact_mod_cast same, ?_⟩; intro i
          have z := single_le_sum (f := fun i => limit (f i) - R (f i))
              (fun i _ => gap i) (mem_univ i)
          rw [sum_sub_distrib, id] at z; apply (point i).2.1; linarith only [z, same, actual, gap i]
        · rintro ⟨size, policy⟩
          have eq : (∑ i, R (f i))=∑ i, limit (f i) :=
            sum_congr rfl (fun i _ => (point i).2.2 (policy i))
          rw [id, size] at eq; apply (mul_right_cancel₀ pos.ne'); linarith only [actual, eq, value]
    let f := fun i : Fin n => if i.val<n / m then E else U
    have exc : excluded f=univ.filter (fun i : Fin n => i.val<n / m) := by
      ext i; dsimp [excluded, f]; by_cases h : i.val<n / m <;> simp [h, ae, au]
    have size : (excluded f).card=n / m := by
      rw [exc]
      have eq : (univ.filter fun i : Fin n => i.val<n / m).image Fin.val=range (n / m) := by
        ext k; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]; constructor
        · rintro ⟨v, h, rfl⟩; exact h
        · intro lt; exact ⟨⟨k, lt_of_lt_of_le lt (Nat.div_le_self ..)⟩, lt, rfl⟩
      rw [← card_image_of_injective _ Fin.val_injective, eq, card_range]
    have legal : ok f := by
      refine ⟨?_, ?_⟩
      · intro i; dsimp [f]; split_ifs <;> norm_num [E, U]
      · rw [size]; exact Nat.div_mul_le_self ..
    have chosen : avg f=V n := (bound f legal).2.2 ⟨size, fun i => by
      dsimp [f]; split_ifs <;> first | exact be.symm | exact bu.symm⟩
    refine ⟨⟨⟨f, legal, chosen⟩, ?_⟩, fun q h => (bound q h).2⟩
    rintro _ ⟨q, h, rfl⟩; exact (bound _ h).1
  · dsimp [V]; rw [Nat.mul_div_cancel _ mp, Nat.div_self mp]; push_cast; ring
  · intro n mn room
    have quot k (a : m≤k) (b : k<2 * m) : k / m=1 := by
      apply Nat.div_eq_of_lt_le <;> first | simpa using a | simpa using b
    dsimp [V]; rw [quot n mn (by omega), quot (n + 1) (by omega) room]
    push_cast; have p : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
    linarith only [one_div_lt_one_div_of_lt p (show (n : ℝ)<n + 1 by linarith)]

end MathlibExt.GameTheory.TwoPartUsageCliff
