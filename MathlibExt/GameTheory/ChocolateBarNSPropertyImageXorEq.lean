/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ChocolateBarNSProperty
import Batteries.Data.Nat.Bitwise.Lemmas
import Mathlib.Data.Nat.Bitwise
import MathlibExt.Data.Nat.DyadicBlock

/-!
# Nim-sum images for an NS function

`HasNSProperty.image_xor_eq` shows that the nim-sum image below a width is unchanged when a
legal height is clamped by an NS function. For a monotone function,
`hasNSProperty_iff_image_xor_eq` shows that this identity at every legal height also implies
the NS property.

Source: Ryohei Miyadera, Hikaru Manabe and Aditi Singh, *Generalizations of
Two-Dimensional and Three-Dimensional Chocolate Bar Games*, INTEGERS 25 (2025),
Article G3, Lemma 5, equation (20).
-/

namespace MetaMathlibExt.HasNSProperty

/-- **Nim-sum image identity for one NS function.** Let $g : \mathbb{N} \to \mathbb{N}$ have the
NS property and let $x, z \in \mathbb{N}$ with $x \le g(z)$. Writing $\oplus$ for the nim-sum
(bitwise exclusive or) of natural numbers, the sets $\{x \oplus w : w < z\}$ and
$\{\min(g(w), x) \oplus w : w < z\}$ are equal, where $w$ ranges over the natural numbers.

Source: Ryohei Miyadera, Hikaru Manabe and Aditi Singh, *Generalizations of
Two-Dimensional and Three-Dimensional Chocolate Bar Games*, INTEGERS 25 (2025),
Article G3, Lemma 5, equation (20) (`integers-2025-G3-lem-5`). -/
public theorem image_xor_eq {g : ℕ → ℕ} (hg : HasNSProperty g)
    {x z : ℕ} (hx : x ≤ g z) :
    {c | ∃ w < z, c = x ^^^ w} = {c | ∃ w' < z, c = min (g w') x ^^^ w'} := by
  have h := image_foldl_xor_eq_image_min (m := 1) (f := fun _ ↦ g) (x := fun _ ↦ x)
    (fun _ ↦ hg) (fun _ ↦ hx)
  simpa only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil, Nat.zero_xor,
    min_comm x] using h

end MetaMathlibExt.HasNSProperty

namespace MetaMathlibExt

/-- **The NS property and the nim-sum image identity.** Let $f : \mathbb{N} \to \mathbb{N}$ be
monotone. Then $f$ has the NS property if and only if, for all $x, z \in \mathbb{N}$ with
$x \le f(z)$, the sets $\{x \oplus w : w < z\}$ and $\{\min(f(w), x) \oplus w : w < z\}$ are
equal. Here $w$ ranges over the natural numbers and $\oplus$ is nim-sum (bitwise exclusive or). -/
public theorem hasNSProperty_iff_image_xor_eq {f : ℕ → ℕ} (hf : Monotone f) :
    HasNSProperty f ↔ ∀ x z, x ≤ f z →
      {c | ∃ w < z, c = x ^^^ w} = {c | ∃ w' < z, c = min (f w') x ^^^ w'} := by
  refine ⟨fun h x z hx ↦ h.image_xor_eq hx, ?_⟩
  intro hwidth
  -- It suffices to check adjacent widths in each dyadic block.
  have hadj (a j : ℕ) (ha : a / 2 ^ (j + 1) = (a + 1) / 2 ^ (j + 1)) :
      f a / 2 ^ j = f (a + 1) / 2 ^ j := by
    apply le_antisymm (Nat.div_le_div_right (hf (Nat.le_succ a)))
    by_contra! hlt
    obtain ⟨c, i, t, hji, ht, hy, hX⟩ := exists_split_of_div_two_pow_lt hlt
    let z := a + 1
    let y := f a
    let X := c * 2 ^ (i + 1) + 2 ^ i
    let d := y ^^^ X
    have hzi : a / 2 ^ (i + 1) = z / 2 ^ (i + 1) := by
      have hexp : i + 1 = j + 1 + (i - j) := by omega
      simpa only [Function.comp_apply, Nat.div_div_eq_div_mul, ← pow_add, ← hexp] using
        congrArg (fun n : ℕ ↦ n / 2 ^ (i - j)) ha
    have hyX : y < X := by
      change f a < _
      rw [hy]
      exact Nat.add_lt_add_left ht _
    have hyz : y ≤ f z := hf (Nat.le_succ a)
    have heq : {m | ∃ w < z, m = y ^^^ w} = {m | ∃ w < z, m = X ^^^ w} := by
      rw [hwidth y z hyz, hwidth X z hX]
      ext m
      have hmin (w : ℕ) (hw : w < z) : min (f w) y = min (f w) X := by
        have hle : f w ≤ y := hf (Nat.le_of_lt_succ hw)
        rw [min_eq_left hle, min_eq_left (hle.trans hyX.le)]
      exact ⟨fun ⟨w, hw, hm⟩ ↦ ⟨w, hw, (hmin w hw) ▸ hm⟩,
        fun ⟨w, hw, hm⟩ ↦ ⟨w, hw, (hmin w hw).symm ▸ hm⟩⟩
    have hinv (w : ℕ) (hw : w < z) : w ^^^ d < z := by
      have hmem : y ^^^ w ∈ {m | ∃ v < z, m = y ^^^ v} := ⟨w, hw, rfl⟩
      rw [heq] at hmem
      obtain ⟨v, hv, hvw⟩ := hmem
      have h : v = w ^^^ d := calc
        v = X ^^^ (X ^^^ v) := (Nat.xor_xor_cancel_left X v).symm
        _ = X ^^^ (y ^^^ w) := by rw [← hvw]
        _ = w ^^^ d := by
          change X ^^^ (y ^^^ w) = w ^^^ (y ^^^ X)
          rw [← Nat.xor_assoc, Nat.xor_comm X y, Nat.xor_comm (y ^^^ X) w]
      exact h ▸ hv
    -- After dropping the low i bits, the mask is 1, so it swaps the two halves of a block.
    have hp := Nat.two_pow_pos i
    have hbase (b : ℕ) : b * 2 ^ (i + 1) = (b * 2) * 2 ^ i := by
      rw [pow_succ, mul_comm (2 ^ i) 2, mul_assoc]
    have hdy : y / 2 ^ i = c * 2 := by
      change f a / 2 ^ i = _
      rw [hy, hbase]
      apply Nat.div_eq_of_lt_le (Nat.le_add_right _ _)
      rwa [Nat.add_mul, Nat.one_mul, Nat.add_lt_add_iff_left]
    have hdX : X / 2 ^ i = c * 2 + 1 := calc
      _ = ((c * 2 + 1) * 2 ^ i) / 2 ^ i := by dsimp only [X]; rw [hbase, add_mul, one_mul]
      _ = _ := Nat.mul_div_cancel _ hp
    have hd : d / 2 ^ i = 1 := by
      have hc : Even (c * 2) := ⟨c, by omega⟩
      change (y ^^^ X) / 2 ^ i = 1
      rw [Nat.xor_div_two_pow, hdy, hdX, ← Nat.xor_one_of_even hc, Nat.xor_xor_cancel_left]
    have hcross : ∀ w : ℕ, (w ^^^ d) / 2 ^ i = (w / 2 ^ i) ^^^ 1 := by
      intro w
      rw [Nat.xor_div_two_pow, hd]
    by_cases hz : Even (z / 2 ^ i)
    · let b := z / 2 ^ (i + 1)
      let start := b * 2 ^ (i + 1)
      have hstart : start < z := by
        have hba : start ≤ a := by
          simpa only [start, b, ← hzi] using Nat.div_mul_le_self a (2 ^ (i + 1))
        exact Nat.lt_succ_of_le hba
      have hquot : z / 2 ^ i / 2 = b := by
        change z / 2 ^ i / 2 = z / 2 ^ (i + 1)
        rw [Nat.div_div_eq_div_mul, pow_succ]
      have hsame : start / 2 ^ i = z / 2 ^ i := by
        change b * 2 ^ (i + 1) / 2 ^ i = _
        rw [hbase, Nat.mul_div_cancel _ hp]
        rcases hz with ⟨q, hq⟩
        omega
      have himage := Nat.div_le_div_right (hinv start hstart).le (c := 2 ^ i)
      rw [hcross, hsame, Nat.xor_one_of_even hz] at himage
      omega
    · have ho : Odd (z / 2 ^ i) := Nat.not_even_iff_odd.mp hz
      have hsmall : z ^^^ d < z := by
        by_contra! hn
        have hquot := Nat.div_le_div_right hn (c := 2 ^ i)
        rw [hcross, Nat.xor_one_of_odd ho] at hquot
        rcases ho with ⟨q, hq⟩
        omega
      simpa only [Nat.xor_xor_cancel_right, lt_irrefl] using hinv (z ^^^ d) hsmall
  refine ⟨hf, fun a b i hi hab ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  change f a / 2 ^ j = f b / 2 ^ j
  wlog hle : a ≤ b generalizing a b
  · exact (this b a hab.symm (by omega)).symm
  induction b, hle using Nat.le_induction with
  | base => rfl
  | succ b hab' ih =>
    have h := Nat.div_le_div_right hab' (c := 2 ^ (j + 1))
    have h' : b / 2 ^ (j + 1) ≤ (b + 1) / 2 ^ (j + 1) :=
      Nat.div_le_div_right (Nat.le_succ b)
    change a / 2 ^ (j + 1) = (b + 1) / 2 ^ (j + 1) at hab
    have hb : a / 2 ^ (j + 1) = b / 2 ^ (j + 1) := by omega
    exact (ih hb).trans (hadj b j (hb.symm.trans hab))

end MetaMathlibExt
