/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Randomized bundle prices under unknown pairing of valuations -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BundlePriceAmbiguity

/-- **Receipts from three bundle prices.** Each good has value $L$ or $H$, $0<L<H$,
and each is high for a fraction $p$ of buyers. Write $s$ for the fraction with two high
values. A buyer purchases the additive bundle on equality. Choose price $L+H$ with
probability $u$, price $2H$ with probability $v$, and price $2L$ otherwise. The price
draw is independent of the buyer drawn from this population. The three prices are the
possible positive willingness-to-pay levels. Every $s∈[0,p]$ is feasible when $p≤1/2$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 16.2, p. 297, discusses two items
with additive values. The posted bundle price lottery is defined here. -/
def revenue (L H p u v s : ℝ) := (1 - u - v) * (2 * L) + u * (L + H) * (2 * p - s) + v * (2 * H) * s

/-- **Every price lottery maximizing guaranteed bundle revenue.** Assume $0<L<H$ and $0<p≤1/2$.
Set $M=L+H$, $K=2H$ and $A=2pMK/(M+K)$. The guaranteed receipts are $Z=\max(2L,A)$.
Any optimal policy equalizes the slope in the unknown overlap, $uM=vK$. When $A>2L$
there is no low-price mass and the two probabilities are $K/(M+K)$ and $M/(M+K)$.
When $A<2L$ the low price alone wins. At equality every mixture of that low price and
the balancing lottery is optimal. A single interior overlap $2pM/(M+K)$ bounds every
lottery, while an optimal lottery earns the same amount across all feasible overlaps.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 16.2, p. 297, gives an additive
valuation example. The robust value and identification of all lotteries are proved here. -/
theorem robust (L H p : ℝ) (low : 0 < L) (rise : L < H) (mass : p ∈ Set.Ioc 0 (1 / 2)) :
    let M := L + H; let K := 2 * H; let s := 2 * p * M / (M + K)
    let A := K * s; let Z := max (2 * L) A
    let ok := fun u v : ℝ => 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1
    let safe := fun u v z => ∀ x ∈ Set.Icc (0 : ℝ) p, z ≤ revenue L H p u v x
    s ∈ Set.Ioo 0 p ∧ 0 ≤ 1 - 2 * p + s ∧ IsGreatest {z | ∃ u v, ok u v ∧ safe u v z} Z ∧
      ∀ u v, ok u v → (safe u v Z ↔ u * M=v * K ∧
        (1 - u - v) * (Z - 2 * L)=0 ∧ (u + v) * (Z - A)=0) := by
  intro M K s A Z ok safe
  have mp : 0 < M := add_pos low (low.trans rise); have kp : 0 < K := by dsimp [K]; linarith
  have den := add_pos mp kp; have sp : 0 < s := div_pos (mul_pos (by linarith [mass.1]) mp) den
  have sk : M < K := by dsimp [M, K]; linarith
  have st : s < p := (div_lt_iff₀ den).2 (by nlinarith only [mul_pos mass.1 (sub_pos.mpr sk)])
  have ms : M * (2 * p - s)=A := by
    have z : s * (M + K)=2 * p * M := div_mul_cancel₀ _ den.ne'
    dsimp [A]; linarith only [z]
  have atS u v : revenue L H p u v s=(1 - u - v) * (2 * L) + (u + v) * A := by
    change (1 - u - v) * (2 * L) + u * M * (2 * p - s) + v * K * s=_
    change M * (2 * p - s)=K * s at ms; dsimp [A]; linear_combination u * ms
  have delta u v x : revenue L H p u v x - revenue L H p u v s=(v * K - u * M) * (x - s) := by
    dsimp [revenue, K, M]; ring
  have LZ : 2 * L ≤ Z := le_max_left ..; have AZ : A ≤ Z := le_max_right ..
  have cap u v (good : ok u v) : revenue L H p u v s ≤ Z := by
    rw [atS]; nlinarith only [mul_nonneg (sub_nonneg.mpr good.2.2) (sub_nonneg.mpr LZ),
      mul_nonneg (add_nonneg good.1 good.2.1) (sub_nonneg.mpr AZ)]
  have char u v (good : ok u v) : safe u v Z ↔
      u * M=v * K ∧ (1 - u - v) * (Z - 2 * L)=0 ∧ (u + v) * (Z - A)=0 := by
    constructor
    · intro all; have hit := le_antisymm (cap u v good) (all s ⟨sp.le, st.le⟩)
      have a := all 0 ⟨le_rfl, mass.1.le⟩; have b := all p ⟨mass.1.le, le_rfl⟩
      have flat : u * M=v * K := by
        rcases lt_trichotomy (u * M) (v * K) with l|same|g
        · nlinarith only [a, hit, delta u v 0, mul_pos (sub_pos.mpr l) sp]
        · exact same
        · nlinarith only [b, hit, delta u v p, mul_pos (sub_pos.mpr g) (sub_pos.mpr st)]
      have eq : (1 - u - v) * (Z - 2 * L) + (u + v) * (Z - A)=0 := by linarith only [hit, atS u v]
      exact ⟨flat, (add_eq_zero_iff_of_nonneg
        (mul_nonneg (by linarith [good.2.2]) (sub_nonneg.mpr LZ))
        (mul_nonneg (add_nonneg good.1 good.2.1) (sub_nonneg.mpr AZ))).1 eq⟩
    · rintro ⟨flat, x, y⟩ k _; have e := delta u v k; rw [flat, sub_self, zero_mul] at e
      linarith only [e, atS u v, x, y]
  refine ⟨⟨sp, st⟩, by linarith [mass.2],⟨?_, ?_⟩, char⟩
  · rcases le_total A (2 * L) with l|g
    · have good : ok 0 0 := by dsimp [ok]; norm_num
      exact ⟨0, 0, good, (char 0 0 good).2 (by simp [Z, max_eq_left l])⟩
    · let u := K / (M + K); let v := M / (M + K)
      have sum : u + v=1 := by dsimp [u, v]; field_simp [den.ne']; ring
      have good : ok u v := ⟨(div_pos kp den).le, (div_pos mp den).le, sum.le⟩
      refine ⟨u, v, good, (char u v good).2 ⟨?_, ?_, ?_⟩⟩
      · dsimp [u, v]; ring
      · have zero : 1 - u - v=0 := by linarith only [sum]
        rw [zero, zero_mul]
      · rw [show Z=A from max_eq_right g, sub_self, mul_zero]
  · rintro z ⟨u, v, good, h⟩; exact (h s ⟨sp.le, st.le⟩).trans (cap u v good)

end MathlibExt.GameTheory.BundlePriceAmbiguity
