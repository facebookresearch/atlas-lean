/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Preventing breakaway under wholesale and spot purchasing -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.WholesaleLotExit
open Finset

/-- **Charges that no group can beat by shopping independently.** There are $n$
buyers with one unit of demand each. Spot units cost one and a carton of $q$ units
costs $c$. A group can mix the two purchasing methods and discard surplus goods.
Its assessed charges must not exceed the bill for any feasible outside order.
The buyer labels have no effect on prices or available packages.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 12.2, p. 205, describes stability
against groups taking their own alternative. The purchasing options are specified here. -/
def stable {n : ℕ} (q : ℕ) (c : ℝ) (x : Fin n → ℝ) :=
  ∀ S : Finset (Fin n),∀ a b : ℕ, S.card≤q * a + b → (∑ i ∈ S, x i)≤c * a + b

/-- **The leftover order sets the price where keeping a wholesale club costs most.**
Each of $n=qk+r$ buyers needs one unit, with $q≥3$, $k≥1$ and $0<r<q$. Among
all charges secure against breakaway, even unequal ones, the greatest total is
$nc/q$ for every carton price $0≤c≤q$. Subtract this collectible amount from the
least bill for a feasible grand order. The resulting subsidy, as the carton price
varies, peaks uniquely at $c=r$: its height is $r(q-r)/q$. With just one extra
buyer and carton price $q-1$, a balanced equal assessment that pays the full bill
survives every test on fewer than $q$ buyers but fails for a group of size $q$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 12.2, p. 205, provides the group
comparison. Mixed purchasing and the subsidy peak are derived here. -/
theorem club (q k r : ℕ) (large : 3 ≤ q) (someLot : 1 ≤ k) (remainder : 0 < r) (small : r < q) :
    let n := q * k + r; let cost := fun (c : ℝ) => k * c + min (r : ℝ) c
    let total := fun (c : ℝ) => (n : ℝ) * c / q; let sub := fun c => cost c - total c
    (∀ c ∈ Set.Icc (0 : ℝ) q, IsGreatest {v | ∃ x : Fin n → ℝ, stable q c x ∧ (∑ i, x i)=v}
      (total c) ∧ IsLeast {v | ∃ a b : ℕ, n≤q * a + b ∧ v=c * a + b} (cost c) ∧
      sub c≤(r : ℝ) * (q - r) / q ∧ (sub c=(r : ℝ) * (q - r) / q ↔ c=r)) ∧
      (k=1 → r=1 → let price : ℝ := (q : ℝ) - 1; let fee := (q : ℝ) / (q + 1)
        (n : ℝ) * fee=cost price ∧ ¬stable (n := n) q price (fun _ => fee) ∧
          ∀ m<q,∀ a b : ℕ, m≤q * a + b → (m : ℝ) * fee≤price * a + b) := by
  intro n cost total sub
  have qp : 0<(q : ℝ) := by exact_mod_cast (show 0<q by omega)
  have qr : (r : ℝ)<q := by exact_mod_cast small
  have rp : 0<(r : ℝ) := by exact_mod_cast remainder
  have nn : q≤n := by dsimp [n]; nlinarith [Nat.mul_le_mul_left q someLot]
  have : NeZero n := ⟨by omega⟩
  have identity : (n : ℝ)=(q : ℝ) * k + r := by dsimp [n]; push_cast; ring
  have bound (c : ℝ) (x : Fin n → ℝ) (sx : stable q c x) : (∑ i, x i)≤total c := by
    obtain ⟨S, _, card⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using nn)
    have row (t : Fin n) : (∑ i ∈ S, x (i + t))≤c := by
      let e := Equiv.addRight t
      have v := sx (S.map e.toEmbedding) 1 0 (by simp [card])
      simpa [e] using v
    have sumRows := sum_le_sum (fun t (_ : t ∈ (univ : Finset (Fin n))) => row t)
    rw [sum_comm] at sumRows
    have perm i : (∑ t : Fin n, x (i + t))=∑ t : Fin n, x t :=
      Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)
    simp_rw [perm] at sumRows
    simp only [sum_const, card, card_univ, Fintype.card_fin, nsmul_eq_mul] at sumRows
    exact (le_div_iff₀ qp).2 (by linarith only [sumRows])
  refine ⟨?_, ?_⟩
  · intro c hc; have cn := hc.1; have cu := hc.2
    have flat : stable (n := n) q c (fun _ => c / q) := by
      intro S a b cap; simp only [sum_const, nsmul_eq_mul]
      have d : (S.card : ℝ)≤(q : ℝ) * a + b := by exact_mod_cast cap
      have eq : (S.card : ℝ) * (c / q)=((S.card : ℝ) * c) / q := by ring
      rw [eq]; apply (div_le_iff₀ qp).2
      nlinarith only [mul_le_mul_of_nonneg_right d cn,
        mul_le_mul_of_nonneg_right cu (Nat.cast_nonneg b)]
    have base : (∑ _ : Fin n, c / q)=total c := by simp [total, mul_div_assoc]
    refine ⟨⟨⟨_, flat, base⟩, ?_⟩,⟨?_, ?_⟩, ?_, ?_⟩
    · rintro v ⟨x, sx, rfl⟩; exact bound _ _ sx
    · rcases le_total (r : ℝ) c with l|h
      · exact ⟨k, r, by dsimp [n]; omega, by dsimp [cost]; rw [min_eq_left l]; ring⟩
      · refine ⟨k + 1, 0, ?_, ?_⟩
        · dsimp [n]; nlinarith
        · dsimp [cost]; rw [min_eq_right h]; push_cast; ring
    · rintro v ⟨a, b, cap, rfl⟩; have d : (n : ℝ)≤(q : ℝ) * a + b := by exact_mod_cast cap
      rcases le_or_gt a k with lo|hi
      · have t : 0≤(k : ℝ) - a := by exact sub_nonneg.mpr (by exact_mod_cast lo)
        dsimp [cost]; nlinarith only [identity, d, min_le_left (r : ℝ) c,
          mul_le_mul_of_nonneg_right cu t]
      · have t : (k : ℝ) + 1≤a := by exact_mod_cast (show k + 1≤a by omega)
        dsimp [cost]; nlinarith only [min_le_right (r : ℝ) c,
          mul_le_mul_of_nonneg_left t cn, (Nat.cast_nonneg b : (0 : ℝ)≤b)]
    · dsimp [sub, cost, total]; rw [identity]; rcases le_total (r : ℝ) c with l|h
      · rw [min_eq_left l]; field_simp; nlinarith only [mul_le_mul_of_nonneg_left l rp.le]
      · rw [min_eq_right h]; field_simp
        nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr qr.le)]
    · dsimp [sub, cost, total]; rw [identity]; constructor
      · intro eq; rcases lt_trichotomy (r : ℝ) c with l|e|h
        · rw [min_eq_left l.le] at eq; field_simp at eq
          nlinarith only [eq, mul_pos rp (sub_pos.mpr l)]
        · exact e.symm
        · rw [min_eq_right h.le] at eq; field_simp at eq
          nlinarith only [eq, mul_pos (sub_pos.mpr h) (sub_pos.mpr qr)]
      · rintro rfl; rw [min_self]; field_simp; ring
  · rintro rfl rfl price fee
    have Q : (3 : ℝ)≤q := by exact_mod_cast large
    have f : fee * ((q : ℝ) + 1)=q := div_mul_cancel₀ _ (by linarith)
    have low : fee<1 := by dsimp [fee]; apply (div_lt_iff₀ (by linarith)).2; linarith
    have n1 : (n : ℝ)=q + 1 := by dsimp [n]; push_cast; ring
    have bill : cost price=q := by
      dsimp [cost, price]; norm_num; rw [min_eq_left (by linarith)]; ring
    refine ⟨by rw [bill, n1]; linarith only [f], ?_, ?_⟩
    · intro ok; have v := bound price _ ok
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at v
      dsimp [total, price] at v; rw [n1] at v; apply (le_div_iff₀ qp).1 at v
      have bal : ((q : ℝ) + 1) * fee=q := by linarith only [f]
      rw [bal] at v; nlinarith only [v]
    · intro m hm a b reach; have mt : (m : ℝ) + 1≤q := by exact_mod_cast (show m + 1≤q by omega)
      have mq : (m : ℝ)≤(q : ℝ) - 1 := by linarith
      by_cases e : a=0
      · subst a; simp only [Nat.mul_zero, Nat.zero_add] at reach
        simp only [Nat.cast_zero, mul_zero, zero_add]
        have mb : (m : ℝ)≤b := by exact_mod_cast reach
        nlinarith only [mb, mul_le_mul_of_nonneg_left low.le (Nat.cast_nonneg m)]
      · have ap : (1 : ℝ)≤a := by exact_mod_cast (show 1≤a by omega)
        dsimp [price]; nlinarith only [mul_le_mul_of_nonneg_left low.le (Nat.cast_nonneg m), mq,
          mul_le_mul_of_nonneg_left ap (show 0≤(q : ℝ) - 1 by linarith),
          (Nat.cast_nonneg b : (0 : ℝ)≤b)]

end MathlibExt.GameTheory.WholesaleLotExit
