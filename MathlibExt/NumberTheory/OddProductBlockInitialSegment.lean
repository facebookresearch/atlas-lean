/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedOddProductPowers
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-! # Initial segments of an odd product block -/

namespace MetaMathlibExt

private def shiftedBlock (x e : ℕ) : ℤ :=
  ∏ i ∈ oddBelowTwoPow e, ((x : ℤ) + i)

private theorem shiftedBlock_eq (x e : ℕ) (hx : Even x) :
    shiftedBlock x e = (oddRangeProduct (x + 1) (x + 2 ^ e - 1) : ℤ) := by
  classical
  unfold shiftedBlock oddRangeProduct
  push_cast
  apply Finset.prod_bij' (fun i _ ↦ x + i) (fun j _ ↦ j - x)
  · intro i hi
    obtain ⟨h1, h2, h3⟩ := (mem_oddSet _ _).mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx.add_odd h3⟩
  · intro j hj
    obtain ⟨⟨hl, hu⟩, ho⟩ := Finset.mem_filter.mp hj |>.imp_left Finset.mem_Icc.mp
    have h := Nat.two_pow_pos e
    apply (mem_oddSet _ _).mpr
    refine ⟨by omega, by omega, ?_⟩
    rw [Nat.odd_iff] at ho ⊢
    have he := Nat.even_iff.mp hx
    omega
  · intro i _; omega
  · intro j hj
    have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    omega
  · intro i _; simp

private theorem shiftedBlock_double (x e : ℕ) (hx : Even x) (he : 1 ≤ e) :
    shiftedBlock x (e + 1) = shiftedBlock x e * shiftedBlock (x + 2 ^ e) e := by
  have hp : Even (2 ^ e : ℕ) := Even.pow_of_ne_zero even_two (by omega)
  rw [shiftedBlock_eq _ _ hx, shiftedBlock_eq _ _ hx, shiftedBlock_eq _ _ (hx.add hp)]
  norm_cast
  unfold oddRangeProduct
  rw [← Finset.prod_union]
  · congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, pow_succ]
    have mid : Even (x + 2 ^ e) := hx.add hp
    have hm := Nat.even_iff.mp mid
    have hp' := Nat.two_pow_pos e
    by_cases h : Odd n
    · have hn := Nat.odd_iff.mp h
      simp only [h, and_true]
      omega
    · simp [h]
  · apply Finset.disjoint_left.mpr
    intro n h1 h2
    have ha := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have hb := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
    have hp' := Nat.two_pow_pos e
    omega

private theorem powered_halves (x e j : ℕ) (he : 2 ≤ e) (hx : 2 ^ e ∣ x) :
    shiftedBlock (x + 2 ^ e) e ^ (2 ^ j) ≡ shiftedBlock x e ^ (2 ^ j)
      [ZMOD (2 : ℤ) ^ (3 * e - 1 + j)] := by
  obtain ⟨t, rfl⟩ := hx
  apply Int.modEq_iff_dvd.mpr
  have h := oddSet_product_power_shift_congr (t : ℤ) ((t : ℤ) + 1) j e he
  rw [Finset.prod_pow, Finset.prod_pow] at h
  unfold shiftedBlock
  push_cast
  simpa only [mul_comm (t : ℤ), add_mul, one_mul] using h

private theorem compress_blocks (x d B k j : ℕ) (hd : 2 ≤ d) (hx : Even x)
    (halign : 2 ^ (d + k) ∣ x) (hB : B ≤ 3 * d + k + j - 2) :
    shiftedBlock x (d + k) ^ (2 ^ j) ≡ shiftedBlock x d ^ (2 ^ (k + j))
      [ZMOD (2 : ℤ) ^ B] := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have ha : 2 ^ (d + k) ∣ x := (pow_dvd_pow 2 (by omega : d + k ≤ d + (k + 1))).trans halign
    have step := (powered_halves x (d + k) j (by omega) ha).of_dvd
      (pow_dvd_pow (2 : ℤ) (by omega : B ≤ 3 * (d + k) - 1 + j))
    rw [Nat.add_succ, shiftedBlock_double x (d + k) hx (by omega), mul_pow]
    calc
      _ ≡ shiftedBlock x (d + k) ^ (2 ^ j) * shiftedBlock x (d + k) ^ (2 ^ j)
          [ZMOD (2 : ℤ) ^ B] := step.mul_left _
      _ = shiftedBlock x (d + k) ^ (2 ^ (j + 1)) := by rw [pow_succ (2 : ℕ), pow_mul, sq]
      _ ≡ _ [ZMOD (2 : ℤ) ^ B] := by
        simpa only [Nat.succ_add, Nat.add_succ] using ih (j + 1) ha (by omega)

private theorem shiftedBlock_low (e : ℕ) (he : 3 ≤ e) :
    shiftedBlock (2 ^ e) e ≡ 1 [ZMOD (2 : ℤ) ^ e] := by
  have shift := oddSet_product_linear_shift_congr 1 e (by omega)
  have unshift := oddSet_product_congr e he
  have h₁ : shiftedBlock (2 ^ e) e ≡ (∏ i ∈ oddBelowTwoPow e, (i : ℤ))
      [ZMOD (2 : ℤ) ^ (3 * e - 1)] := by
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    simpa [shiftedBlock] using shift
  have h₂ : (∏ i ∈ oddBelowTwoPow e, (i : ℤ)) ≡ (2 : ℤ) ^ e + 1
      [ZMOD (2 : ℤ) ^ (e + 1)] := by
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    simpa using unshift
  exact ((h₁.of_dvd (pow_dvd_pow _ (by omega))).trans
    (h₂.of_dvd (pow_dvd_pow _ (by omega)))).trans (by simp [Int.modEq_iff_dvd])

private theorem shiftedBlock_one (x : ℕ) : shiftedBlock x 1 = (x : ℤ) + 1 := by
  have hs : oddBelowTwoPow 1 = {1} := by decide
  simp [shiftedBlock, hs]

private theorem full_block (m : ℕ) (hm : 4 ≤ m) :
    (oddProductBlock m : ℤ) = shiftedBlock (2 ^ (m - 1)) (m - 1) := by
  have evenX : Even (2 ^ (m - 1) : ℕ) := even_two.pow_of_ne_zero (by omega)
  rw [shiftedBlock_eq _ _ evenX, oddProductBlock_eq]
  have hs : m = m - 1 + 1 := by omega
  have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    conv_lhs => rw [hs, pow_succ]
    omega
  rw [hpow]

/--
**Initial-segment congruence for the odd product block.** For natural numbers $l$ and $u$ write
$\operatorname{odpr}(l, u)$ for the product of the odd integers $j$ with $l \le j \le u$, and let
$h(m) = \operatorname{odpr}(2^{m-1}+1, 2^m-1)$. Let $m \ge 4$ and $B$ be natural numbers with
$m - 1 \le B \le 3m - 7$, and put $d = \lfloor (B + 4 - m)/2 \rfloor$, that is,
$d = 2 + \lfloor (B - m)/2 \rfloor$ (so $d = 1$ when $B = m - 1$). Then
$$
h(m) \equiv \operatorname{odpr}\bigl(2^{m-1}+1,\ 2^{m-1}+2^d-1\bigr)^{2^{m-1-d}} \pmod{2^B}.
$$

The paper prints the hypotheses $2 \le m - 1 \le B \le 3m - 7$, which also allow $(m, B) = (3, 2)$.
There $d = 1$, $h(3) = 35$ and the right-hand side is $5^2 = 25$, but $35 - 25 = 10$ is not
divisible by $4$. Requiring $m \ge 4$ removes exactly that case and keeps every other printed case.

Source: Donald M. Davis, *Some 2-adic Integers Related to the Odd Part of 2^e!*, Journal of Integer
Sequences 29 (2026), Article 26.3.1, Theorem 4.
-/
public theorem oddProductBlock_congr_initial_segment
    (m B : ℕ) (hm : 4 ≤ m) (hmB : m - 1 ≤ B) (hB : B ≤ 3 * m - 7) :
    let d := (B + 4 - m) / 2
    (2 : ℤ) ^ B ∣ (oddProductBlock m : ℤ) -
      (oddRangeProduct (2 ^ (m - 1) + 1) (2 ^ (m - 1) + 2 ^ d - 1) : ℤ) ^
        (2 ^ (m - 1 - d)) := by
  dsimp only
  let d := (B + 4 - m) / 2
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hd' : d ≤ m - 1 := by dsimp [d]; omega
  have evenX : Even (2 ^ (m - 1) : ℕ) := even_two.pow_of_ne_zero (by omega)
  change (2 : ℤ) ^ B ∣ (oddProductBlock m : ℤ) -
    (oddRangeProduct _ (2 ^ (m - 1) + 2 ^ d - 1) : ℤ) ^ (2 ^ (m - 1 - d))
  rw [full_block m hm, ← shiftedBlock_eq _ _ evenX]
  apply Int.modEq_iff_dvd.mp
  symm
  by_cases h : d = 1
  · have hB' : B = m - 1 := by dsimp [d] at h; omega
    rw [h, hB', shiftedBlock_one, Nat.cast_pow, Nat.cast_ofNat]
    refine (shiftedBlock_low (m - 1) (by omega)).trans ?_
    have one : (1 : ℤ) ≡ 2 ^ (m - 1) + 1 [ZMOD (2 : ℤ) ^ (m - 1)] := by
      simp [Int.modEq_iff_dvd]
    simpa using one.pow (2 ^ (m - 1 - 1))
  · have heq : d + (m - 1 - d) = m - 1 := by omega
    have hb : B ≤ 3 * d + (m - 1 - d) + 0 - 2 := by dsimp [d] at *; omega
    have hcompress := compress_blocks (2 ^ (m - 1)) d B (m - 1 - d) 0 (by omega) evenX
      (by rw [heq]) hb
    simpa only [heq, pow_zero, pow_one, Nat.add_zero] using hcompress

end MetaMathlibExt
