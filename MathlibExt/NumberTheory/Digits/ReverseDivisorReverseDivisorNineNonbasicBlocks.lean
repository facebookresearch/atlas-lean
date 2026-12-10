/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Nat.Digits.Reverse
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Outer blocks of decimal reverse divisors with quotient nine

Let $S_r = 11 (10^{r+2} - 1)$, the number with decimal digits $1\,0\,9^r\,8\,9$. If the decimal
reversal of a positive integer $n$ is $9n$, then $n$ begins and ends with the same block $S_r$,
and the reversals of $11 n$ (for $r = 0$) and of $(10^{r+1} + 1) n$ (for $r \ge 1$) begin and end
with explicit digit strings. This is Lemma 3 of Ayad and Bouchenna, stated there for non-basic
reverse divisors; the proof here does not use that $n$ is non-basic.

## Proof

Write $a_i$ for the decimal digits of $n$, which has $L$ digits, and $c_i$ for the carry into
position $i$ of the product $9n$. Since the reversal of $n$ is $9n$, column $i$ of the product
reads $9 a_i + c_i = a_{L-1-i} + 10 c_{i+1}$. Taking columns $h$ and $L - 1 - h$ together, the pair
of carries $(c_{L-h}, c_h)$ runs from $(0, 0)$ through $(0, 8)$ and then stays at $(8, 8)$, with
the digits $9$ and $9$, until it moves to $(8, 0)$ and back to $(0, 0)$. This fixes the first and
the last $r + 4$ digits of $n$. The digits of $11 n$ and $(10^{r+1} + 1) n$ at both ends then
follow from the two blocks by direct computation.

## References

* Mohamed Ayad and Rachid Bouchenna, *Which Integer Divides the Reverse of Any of Its
  Multiples?*, INTEGERS 25 (2025), Article A37, Notation 1 and Lemma 3.
-/

public section

namespace MathlibExt.NumberTheory.Digits.ReverseDivisorWanted

/-- Digit `i` of a list read in base ten. -/
private theorem ofDigits_div_pow_mod {l : List ℕ} (hl : ∀ x ∈ l, x < 10) (i : ℕ) :
    Nat.ofDigits 10 l / 10 ^ i % 10 = l.getD i 0 := by
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i (by norm_num) l hl, List.getD_eq_getElem?_getD]
  rcases h : l.drop i with _ | ⟨x, xs⟩
  · have : l.length ≤ i := List.drop_eq_nil_iff.mp h
    simp [List.getElem?_eq_none this]
  · have hx : l[i]? = some x := by
      rw [← List.head?_drop, h]; rfl
    have hxlt : x < 10 := hl x (List.mem_of_mem_drop (h ▸ List.mem_cons_self))
    rw [hx, Nat.ofDigits_cons]
    simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxlt]

/-- Digit `i` of the reversal of `n` is digit `L - 1 - i` of `n`. -/
private theorem reverseDigits_div_pow_mod (n i : ℕ) (hi : i < (Nat.digits 10 n).length) :
    Nat.reverseDigits 10 n / 10 ^ i % 10 = n / 10 ^ ((Nat.digits 10 n).length - 1 - i) % 10 := by
  unfold Nat.reverseDigits
  rw [ofDigits_div_pow_mod (fun x hx => Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hx)),
    ← Nat.getD_digits _ _ (by norm_num : 2 ≤ 10), List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_reverse (by simpa using hi)]

private theorem reverseDigits_lt (n : ℕ) :
    Nat.reverseDigits 10 n < 10 ^ (Nat.digits 10 n).length := by
  have := Nat.ofDigits_lt_base_pow_length (b := 10) (l := (Nat.digits 10 n).reverse) (by norm_num)
    (fun x hx => Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hx))
  simpa [Nat.reverseDigits] using this

/-- The column equation of the product `9 n` at position `i`, with the carry
`9 (n mod 10^i) / 10^i` into that position. -/
private theorem nine_mul_column (n i : ℕ) :
    9 * (n / 10 ^ i % 10) + 9 * (n % 10 ^ i) / 10 ^ i =
      9 * n / 10 ^ i % 10 + 10 * (9 * (n % 10 ^ (i + 1)) / 10 ^ (i + 1)) := by
  have hp : 0 < 10 ^ i := by positivity
  set p := 10 ^ i with hpdef
  have h1 : n % (10 ^ (i + 1)) = n % p + p * (n / p % 10) := Nat.mod_pow_succ
  have h2 : 9 * n % (10 ^ (i + 1)) = 9 * n % p + p * (9 * n / p % 10) := Nat.mod_pow_succ
  have h3 : 9 * (n % p) % p = 9 * n % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have h4 : 9 * (n % 10 ^ (i + 1)) % 10 ^ (i + 1) = 9 * n % 10 ^ (i + 1) := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have e1 := Nat.div_add_mod (9 * (n % p)) p
  have e2 := Nat.div_add_mod (9 * (n % 10 ^ (i + 1))) (10 ^ (i + 1))
  rw [h3] at e1
  rw [h4, h2] at e2
  rw [h1, pow_succ, ← hpdef] at e2
  rw [h1, pow_succ, ← hpdef]
  apply Nat.eq_of_mul_eq_mul_left hp
  linarith [e1, e2]

/-- Reading the top digits one at a time. -/
private theorem div_pow_sub_succ (n L h : ℕ) (hh : h < L) :
    n / 10 ^ (L - (h + 1)) = 10 * (n / 10 ^ (L - h)) + n / 10 ^ (L - 1 - h) % 10 := by
  have hk : L - h = L - 1 - h + 1 := by omega
  rw [show L - (h + 1) = L - 1 - h by omega, hk, pow_succ, ← Nat.div_div_eq_div_mul]
  exact (Nat.div_add_mod _ 10).symm

/-- A positive natural number whose decimal reversal is `9 n` begins and ends with the same
basic block `11 (10^{r+2} - 1)`. -/
private theorem nine_blocks (n : ℕ) (h9 : Nat.reverseDigits 10 n = 9 * n) (hpos : 0 < n) :
    ∃ r : ℕ, (∃ t m : ℕ, m < 10 ^ t ∧ n = (11 * (10 ^ (r + 2) - 1)) * 10 ^ t + m) ∧
        n % 10 ^ (r + 4) = 11 * (10 ^ (r + 2) - 1) := by
  classical
  set L := (Nat.digits 10 n).length with hLdef
  set A : ℕ → ℕ := fun i => n / 10 ^ i % 10 with hAdef
  set c : ℕ → ℕ := fun i => 9 * (n % 10 ^ i) / 10 ^ i with hcdef
  have hA : ∀ i, A i < 10 := fun i => Nat.mod_lt _ (by norm_num)
  have hc : ∀ i, c i ≤ 8 := by
    intro i
    have hp : 0 < 10 ^ i := by positivity
    have : 9 * (n % 10 ^ i) < 9 * 10 ^ i := by
      have := Nat.mod_lt n hp; omega
    have : c i < 9 := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [mul_comm] using this)
    omega
  have hE : ∀ i < L, 9 * A i + c i = A (L - 1 - i) + 10 * c (i + 1) := by
    intro i hi
    have := nine_mul_column n i
    rw [← h9, reverseDigits_div_pow_mod n i hi] at this
    exact this
  have hnlt : n < 10 ^ L := Nat.lt_base_pow_length_digits (by norm_num)
  have hnge : 10 ^ L ≤ 10 * n := Nat.base_pow_length_digits_le 10 n (by norm_num) hpos.ne'
  have hc0 : c 0 = 0 := by simp [hcdef, Nat.mod_one]
  have hcL : c L = 0 := by
    have hrlt := reverseDigits_lt n
    rw [h9] at hrlt
    simp only [hcdef, Nat.mod_eq_of_lt hnlt]
    exact Nat.div_eq_of_lt hrlt
  have hLpos : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · rw [h] at hnlt; omega
    · exact h
  have hAtop : A (L - 1) ≠ 0 := by
    have hpow : 10 ^ L = 10 * 10 ^ (L - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h1 : 10 ^ (L - 1) ≤ n := by omega
    have h2 : n / 10 ^ (L - 1) < 10 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
    have h3 : 1 ≤ n / 10 ^ (L - 1) := (Nat.one_le_div_iff (by positivity)).mpr h1
    simp only [hAdef, Nat.mod_eq_of_lt h2]
    omega
  have pair : ∀ h < L, 9 * A h + c h = A (L - 1 - h) + 10 * c (h + 1) ∧
      9 * A (L - 1 - h) + c (L - 1 - h) = A h + 10 * c (L - h) := by
    intro h hh
    refine ⟨hE h hh, ?_⟩
    have := hE (L - 1 - h) (by omega)
    rwa [show L - 1 - (L - 1 - h) = h by omega, show L - 1 - h + 1 = L - h by omega] at this
  -- step 0
  obtain ⟨e0a, e0b⟩ := pair 0 hLpos
  simp only [Nat.sub_zero, zero_add, hc0, hcL] at e0a e0b
  have hA0 := hA 0
  have hAL1 := hA (L - 1)
  have hc1 := hc 1
  have hcL1 := hc (L - 1)
  have s0 : A (L - 1) = 1 ∧ A 0 = 9 ∧ c (L - 1) = 0 ∧ c 1 = 8 := by omega
  have hL2 : 2 ≤ L := by
    by_contra hcon
    have hL1 : L = 1 := by omega
    have : c 1 = 0 := hL1 ▸ hcL
    omega
  -- step 1
  obtain ⟨e1a, e1b⟩ := pair 1 (by omega)
  simp only [show L - 1 - 1 = L - 2 by omega, Nat.reduceAdd] at e1a e1b
  have := hA 1; have := hA (L - 2); have := hc 2; have := hc (L - 2)
  have s1 : A (L - 2) = 0 ∧ A 1 = 8 ∧ c (L - 2) = 8 ∧ c 2 = 8 := by omega
  have hL3 : 3 ≤ L := by
    by_contra hcon
    have hL1 : L = 2 := by omega
    have : c 2 = 0 := hL1 ▸ hcL
    omega
  -- the loop through the state (8, 8)
  let P : ℕ → Prop := fun h => c (L - h) = 8 ∧ c h = 8
  have hex : ∃ j, 2 ≤ j ∧ ¬ P (j + 1) :=
    ⟨L - 1, by omega, by
      simp only [P, show L - (L - 1 + 1) = 0 by omega, hc0]; omega⟩
  let j := Nat.find hex
  have hj : 2 ≤ j ∧ ¬ P (j + 1) := Nat.find_spec hex
  have hjmin : ∀ j' < j, ¬ (2 ≤ j' ∧ ¬ P (j' + 1)) := fun j' hj' => Nat.find_min hex hj'
  have hjle : j ≤ L - 1 := Nat.find_min' hex ⟨by omega, by
      simp only [P, show L - (L - 1 + 1) = 0 by omega, hc0]; omega⟩
  have hP : ∀ h, 2 ≤ h → h ≤ j → P h := by
    intro h h2 hhj
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · exact ⟨s1.2.2.1, s1.2.2.2⟩
    · obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
      have := hjmin h' (by omega)
      by_contra hcon
      exact this ⟨by omega, hcon⟩
  have hnine : ∀ h, 2 ≤ h → h < j → A h = 9 ∧ A (L - 1 - h) = 9 := by
    intro h h2 hhj
    obtain ⟨p1, p2⟩ := hP h h2 hhj.le
    obtain ⟨q1, q2⟩ := hP (h + 1) (by omega) (by omega)
    obtain ⟨ea, eb⟩ := pair h (by omega)
    rw [show L - (h + 1) = L - 1 - h by omega] at q1
    have := hA h; have := hA (L - 1 - h)
    omega
  -- step j
  obtain ⟨pj1, pj2⟩ := hP j hj.1 le_rfl
  have hnPj := hj.2
  simp only [P, show L - (j + 1) = L - 1 - j by omega] at hnPj
  obtain ⟨eja, ejb⟩ := pair j (by omega)
  have := hA j; have := hA (L - 1 - j); have := hc (j + 1); have := hc (L - 1 - j)
  have sj : A j = 0 ∧ A (L - 1 - j) = 8 ∧ c (L - 1 - j) = 8 ∧ c (j + 1) = 0 := by omega
  have hjL : j + 1 < L := by
    by_contra hcon
    have hjL' : L - 1 - j = 0 := by omega
    rw [hjL', hc0] at sj; omega
  -- step j + 1
  obtain ⟨eka, ekb⟩ := pair (j + 1) hjL
  rw [show L - (j + 1) = L - 1 - j by omega] at ekb
  have := hA (j + 1); have := hA (L - 1 - (j + 1)); have := hc (j + 2)
  have := hc (L - 1 - (j + 1))
  have sk : A (j + 1) = 1 ∧ A (L - 1 - (j + 1)) = 9 := by omega
  -- the low digits
  have hmod : ∀ i, n % 10 ^ (i + 1) = n % 10 ^ i + 10 ^ i * A i := fun i => Nat.mod_pow_succ
  have hlow2 : n % 10 ^ 2 = 89 := by
    have a := hmod 0; have b := hmod 1
    simp only [pow_zero, Nat.mod_one, zero_add, one_mul, pow_one] at a b
    norm_num at b ⊢
    omega
  have hlow : ∀ d, 2 + d ≤ j → n % 10 ^ (2 + d) + 11 = 10 ^ (2 + d) := by
    intro d
    induction d with
    | zero => intro; norm_num at hlow2 ⊢; omega
    | succ d ih =>
      intro hd
      have := hmod (2 + d)
      rw [show 2 + (d + 1) = 2 + d + 1 by omega, this, pow_succ, (hnine (2 + d) (by omega)
        (by omega)).1]
      have := ih (by omega)
      omega
  obtain ⟨r, hr⟩ : ∃ r, j = r + 2 := ⟨j - 2, by omega⟩
  have hlowj := hlow r (by omega)
  rw [show 2 + r = j by omega] at hlowj
  have hend : n % 10 ^ (r + 4) = 11 * (10 ^ (r + 2) - 1) := by
    have a := hmod j
    have b := hmod (j + 1)
    rw [sj.1] at a
    rw [sk.1, a] at b
    have hp : 10 ^ (j + 1) = 10 ^ j * 10 := pow_succ _ _
    rw [show r + 4 = j + 1 + 1 by omega, show r + 2 = j by omega, b]
    omega
  -- the high digits
  set T : ℕ → ℕ := fun h => n / 10 ^ (L - h) with hTdef
  have hT : ∀ h < L, T (h + 1) = 10 * T h + A (L - 1 - h) := fun h hh => div_pow_sub_succ n L h hh
  have hT0 : T 0 = 0 := by simp [hTdef, Nat.div_eq_of_lt hnlt]
  have hT2 : T 2 = 10 := by
    have a := hT 0 (by omega); have b := hT 1 (by omega)
    rw [hT0, Nat.sub_zero, s0.1] at a
    rw [a, show L - 1 - 1 = L - 2 by omega, s1.1] at b
    simpa using b
  have hhigh : ∀ d, 2 + d ≤ j → T (2 + d) + 1 = 11 * 10 ^ d := by
    intro d
    induction d with
    | zero => intro; simp [hT2]
    | succ d ih =>
      intro hd
      rw [show 2 + (d + 1) = 2 + d + 1 by omega, hT (2 + d) (by omega),
        (hnine (2 + d) (by omega) (by omega)).2, pow_succ]
      have := ih (by omega)
      omega
  have hTj := hhigh r (by omega)
  rw [show 2 + r = j by omega] at hTj
  have hTj2 : T (j + 2) = 11 * (10 ^ (r + 2) - 1) := by
    rw [hT (j + 1) hjL, hT j (by omega), sj.2.1, sk.2]
    have hp : 1 ≤ 10 ^ r := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_add]
    norm_num
    omega
  refine ⟨r, ⟨L - (j + 2), n % 10 ^ (L - (j + 2)), Nat.mod_lt _ (by positivity), ?_⟩, hend⟩
  rw [← hTj2]
  exact (Nat.div_add_mod' n _).symm


/-- Reversal of a concatenation: if `X` has `k` digits, the reversal of `X + 10^k Y` is the
reversal of `Y` followed by the reversal of `X`. -/
private theorem reverseDigits_add_pow_mul (X Y : ℕ) :
    Nat.reverseDigits 10 (X + 10 ^ (Nat.digits 10 X).length * Y) =
      Nat.reverseDigits 10 Y + 10 ^ (Nat.digits 10 Y).length * Nat.reverseDigits 10 X := by
  unfold Nat.reverseDigits
  rw [← Nat.digits_append_digits (by norm_num), List.reverse_append, Nat.ofDigits_append,
    List.length_reverse]

private theorem length_digits_add_pow_mul (X Y : ℕ) :
    (Nat.digits 10 (X + 10 ^ (Nat.digits 10 X).length * Y)).length =
      (Nat.digits 10 X).length + (Nat.digits 10 Y).length := by
  rw [← Nat.digits_append_digits (by norm_num), List.length_append]

private theorem length_digits_eq {X k : ℕ} (h1 : 10 ^ k ≤ 10 * X) (h2 : X < 10 ^ k) :
    (Nat.digits 10 X).length = k := by
  apply le_antisymm ((Nat.digits_length_le_iff (by norm_num) X).mpr h2)
  by_contra hcon
  have h3 := (Nat.digits_length_le_iff (b := 10) (k := k - 1) (by norm_num) X).mp (by omega)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at h2; omega
  · have : 10 ^ k = 10 * 10 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    omega

private theorem reverseDigits_pow_mul (r Y : ℕ) (hY : 0 < Y) :
    Nat.reverseDigits 10 (10 ^ r * Y) = Nat.reverseDigits 10 Y := by
  unfold Nat.reverseDigits
  rw [Nat.digits_base_pow_mul (by norm_num) hY, List.reverse_append, List.reverse_replicate,
    Nat.ofDigits_append_replicate_zero]

private theorem ofDigits_replicate_nine (s : ℕ) :
    Nat.ofDigits 10 (List.replicate s 9) = 10 ^ s - 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, pow_succ]
    have : 1 ≤ 10 ^ s := Nat.one_le_pow _ _ (by norm_num)
    omega

private theorem digits_pow_sub_one (s : ℕ) : Nat.digits 10 (10 ^ s - 1) = List.replicate s 9 := by
  rw [← ofDigits_replicate_nine]
  apply Nat.digits_ofDigits _ (by norm_num)
  · intro l hl; rw [List.eq_of_mem_replicate hl]; norm_num
  · intro h; rw [List.getLast_replicate]; norm_num

private theorem reverseDigits_pow_sub_one (s : ℕ) :
    Nat.reverseDigits 10 (10 ^ s - 1) = 10 ^ s - 1 := by
  rw [Nat.reverseDigits, digits_pow_sub_one, List.reverse_replicate, ofDigits_replicate_nine]

private theorem reverseDigits_nine_pow_sub_eleven (r : ℕ) :
    Nat.reverseDigits 10 (9 * 10 ^ (r + 1) - 11) = 99 * 10 ^ r - 2 := by
  rcases r with _ | s
  · norm_num [Nat.reverseDigits, Nat.ofDigits]
  · have hP : 1 ≤ 10 ^ s := Nat.one_le_pow _ _ (by norm_num)
    have hlen8 : (Nat.digits 10 8).length = 1 := by norm_num
    have hlen89 : (Nat.digits 10 89).length = 2 := by norm_num
    have hrev8 : Nat.reverseDigits 10 8 = 8 := by norm_num [Nat.reverseDigits, Nat.ofDigits]
    have hrev89 : Nat.reverseDigits 10 89 = 98 := by norm_num [Nat.reverseDigits, Nat.ofDigits]
    have hlenN := digits_pow_sub_one s
    have eZ := reverseDigits_add_pow_mul (10 ^ s - 1) 8
    have lZ := length_digits_add_pow_mul (10 ^ s - 1) 8
    rw [hlenN, List.length_replicate, hlen8] at lZ
    rw [hlenN, List.length_replicate, hrev8, hlen8, reverseDigits_pow_sub_one] at eZ
    have hZ : 10 ^ s - 1 + 10 ^ s * 8 = 9 * 10 ^ s - 1 := by omega
    rw [hZ] at eZ lZ
    have eX := reverseDigits_add_pow_mul 89 (9 * 10 ^ s - 1)
    rw [hlen89, eZ, lZ, hrev89] at eX
    have hX : 89 + 10 ^ 2 * (9 * 10 ^ s - 1) = 9 * 10 ^ (s + 1 + 1) - 11 := by
      rw [pow_succ, pow_succ]; omega
    rw [hX] at eX
    rw [eX, pow_succ]
    omega


private theorem reverse_mul_blocks (n r : ℕ)
    (hbeg : ∃ t m : ℕ, m < 10 ^ t ∧ n = (11 * (10 ^ (r + 2) - 1)) * 10 ^ t + m)
    (hend : n % 10 ^ (r + 4) = 11 * (10 ^ (r + 2) - 1)) :
    (∃ t m : ℕ, m < 10 ^ t ∧
        Nat.reverseDigits 10 ((10 ^ (r + 1) + 1) * n) = (99 * 10 ^ r - 2) * 10 ^ t + m) ∧
      Nat.reverseDigits 10 ((10 ^ (r + 1) + 1) * n) % 10 ^ (r + 2) = 11 := by
  obtain ⟨t, m, hm, hn⟩ := hbeg
  have h1 : 10 ^ (r + 1) = 10 * 10 ^ r := by rw [pow_succ]; ring
  have h2 : 10 ^ (r + 2) = 100 * 10 ^ r := by rw [pow_add]; ring
  have h4 : 10 ^ (r + 4) = 10000 * 10 ^ r := by rw [pow_add]; ring
  have h3 : 10 ^ (t + r + 3) = 1000 * 10 ^ r * 10 ^ t := by rw [pow_add, pow_add]; ring
  have hrev11 : Nat.reverseDigits 10 (10 ^ r * 11) = 11 := by
    rw [reverseDigits_pow_mul r 11 (by norm_num)]; norm_num [Nat.reverseDigits, Nat.ofDigits]
  have hlen11 : (Nat.digits 10 (10 ^ r * 11)).length = r + 2 := by
    rw [Nat.digits_base_pow_mul (by norm_num) (by norm_num)]; norm_num
  have hq := Nat.div_add_mod n (10 ^ (r + 4))
  rw [hend, h4] at hq
  rw [h2] at hq hn
  rw [h1, h2]
  have hrevv := reverseDigits_nine_pow_sub_eleven r
  rw [h1] at hrevv
  generalize hP : 10 ^ r = P at *
  generalize hQ : 10 ^ t = Q at *
  generalize n / (10000 * P) = q at hq
  have hP1 : 1 ≤ P := hP ▸ Nat.one_le_pow _ _ (by norm_num)
  have hQ1 : 0 < Q := by rw [← hQ]; positivity
  constructor
  · -- the leading digits of the reversal
    obtain ⟨v, hv⟩ : ∃ v, 90 * P = v + 11 := ⟨90 * P - 11, by omega⟩
    obtain ⟨z, hz⟩ : ∃ z, 10 * P = z + 1 := ⟨10 * P - 1, by omega⟩
    have hS : 11 * (100 * P - 1) = 1000 * P + v + 10 * P := by omega
    rw [hS] at hq
    have hvlen : (Nat.digits 10 v).length = r + 2 :=
      length_digits_eq (by rw [h2]; omega) (by rw [h2]; omega)
    have hM : (10 * P + 1) * n =
        v + 10 ^ (Nat.digits 10 v).length * ((10 * P + 1) * (100 * q + 10) + z) := by
      rw [hvlen, h2, ← hq]
      zify at hv hz ⊢
      linear_combination (-10 * (P : ℤ)) * hv + (100 * (P : ℤ)) * hz
    rw [hM, reverseDigits_add_pow_mul, show v = 9 * (10 * P) - 11 by omega, hrevv]
    exact ⟨_, _, reverseDigits_lt _, by ring⟩
  · -- the trailing digits of the reversal
    obtain ⟨u, hu⟩ : ∃ u, 990 * P = u + 11 := ⟨990 * P - 11, by omega⟩
    have hS : 11 * (100 * P - 1) = 110 * P + u := by omega
    rw [hS] at hn
    set X := Q * u + m * (10 * P + 1) with hX
    have hmlt : m * (10 * P + 1) < Q * (10 * P + 1) := Nat.mul_lt_mul_of_pos_right hm (by omega)
    have hXlt : X < 1000 * P * Q := by nlinarith
    have hXge : 1000 * P * Q ≤ 10 * X := by
      have : Q * (1000 * P) ≤ Q * (10 * u) := Nat.mul_le_mul_left Q (by omega)
      nlinarith
    have hXlen : (Nat.digits 10 X).length = t + r + 3 := by
      exact length_digits_eq (by rw [h3]; exact hXge) (by rw [h3]; exact hXlt)
    have hM : (10 * P + 1) * n = X + 10 ^ (Nat.digits 10 X).length * (P * 11) := by
      rw [hXlen, h3, hn, hX]
      zify at hu ⊢
      linear_combination (-10 * (P : ℤ) * Q) * hu
    rw [hM, reverseDigits_add_pow_mul, hrev11, hlen11, h2, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)


/-- **Outer blocks of reverse divisors with quotient $9$.** Let $n > 0$ be a natural number whose
decimal reversal is $9n$, and write $S_r = 11 (10^{r+2} - 1)$, whose decimal digits are
$1\,0\,9^r\,8\,9$. Say that $x$ begins with $p$ if $x = p \cdot 10^t + m$ for some $t$ and some
$m < 10^t$. Then for some $r$, $n$ begins with $S_r$ and $n \equiv S_r \pmod{10^{r+4}}$. Moreover,
for every $r$ such that $n$ begins with $S_r$ and $n \equiv S_r \pmod{10^{r+4}}$: if $r = 0$, the
decimal reversal of $11 n$ begins with $97$ and is congruent to $11$ modulo $100$; if $r \ge 1$,
the decimal reversal of $(10^{r+1} + 1) n$ begins with $99 \cdot 10^r - 2$ and is congruent to
$11$ modulo $10^{r+2}$.

No hypothesis excludes the basic reverse divisors $n = S_r$ (that case is derived here).

Source: Mohamed Ayad and Rachid Bouchenna, "Which Integer Divides the Reverse of Any of Its
Multiples?", INTEGERS 25 (2025), Article A37, Lemma 3, which states this for non-basic reverse
divisors. -/
theorem reverseDivisor_nine_blocks (n : ℕ)
    (h9 : Nat.reverseDigits 10 n = 9 * n) (hpos : 0 < n) :
    (∃ r : ℕ, (∃ t m : ℕ, m < 10 ^ t ∧ n = (11 * (10 ^ (r + 2) - 1)) * 10 ^ t + m) ∧
        n % 10 ^ (r + 4) = 11 * (10 ^ (r + 2) - 1)) ∧
      ∀ r : ℕ, (∃ t m : ℕ, m < 10 ^ t ∧ n = (11 * (10 ^ (r + 2) - 1)) * 10 ^ t + m) →
        n % 10 ^ (r + 4) = 11 * (10 ^ (r + 2) - 1) →
        (r = 0 → (∃ t m : ℕ, m < 10 ^ t ∧ Nat.reverseDigits 10 (11 * n) = 97 * 10 ^ t + m) ∧
            Nat.reverseDigits 10 (11 * n) % 100 = 11) ∧
        (1 ≤ r → (∃ t m : ℕ,
            m < 10 ^ t ∧ Nat.reverseDigits 10 ((10 ^ (r + 1) + 1) * n) =
            (99 * 10 ^ r - 2) * 10 ^ t + m) ∧
            Nat.reverseDigits 10 ((10 ^ (r + 1) + 1) * n) % 10 ^ (r + 2) = 11) := by
  refine ⟨nine_blocks n h9 hpos, fun r hbeg hend => ⟨fun hr => ?_, fun _ =>
    reverse_mul_blocks n r hbeg hend⟩⟩
  subst hr
  simpa using reverse_mul_blocks n 0 hbeg hend

/-- **Outer blocks of non-basic reverse divisors with quotient $9$.** Let $n$ be a positive
integer whose decimal reversal is $9n$ and which is not basic, meaning that $n \ne S_r$ for
every $r \ge 0$. Then $n$ begins and ends with the same decimal block
$S_r = 1\,0\,9^r\,8\,9 = 11(10^{r+2}-1)$ for some $r$. For every such $r$, if $r=0$, then
$(11n)^*$ begins with $97$ and ends with $11$; if $r\ge 1$, then $((10^{r+1}+1)n)^*$
(the multiplier has digits $1\,0^r\,1$) begins with $9\,8\,9^{r-1}\,8 = 99 \cdot 10^r - 2$
and ends with $0^r\,1\,1$. Here $x^*$ denotes decimal reversal, and powers of a digit in a
block denote repetition.

The hypothesis that $n$ is not basic is not needed: `reverseDivisor_nine_blocks` proves the
conclusion without it.

Source: Mohamed Ayad and Rachid Bouchenna, "Which
Integer Divides the Reverse of Any of Its Multiples?",
INTEGERS 25 (2025), Article A37, Lemma 3 (`integers-2025-A37-lem-3`). "Non-basic
reverse divisor" is read with quotient $9$, as in the
paper's use of the lemma (proof of Proposition 4); for
quotient $4$ the literal claim fails ($21782178$ does
not begin with any $S_r$). "Begins with the digit
string $p$" means $x = p \cdot 10^t + m$ with $m < 10^t$; "ends
with" is a remainder modulo a power of $10$. -/
theorem reverseDivisor_nine_nonbasic_blocks (n : ℕ)
    (h9 : Nat.reverseDigits 10 n = 9 * n) (hpos : 0 < n)
    (_hnb : ∀ r : ℕ, n ≠ 11 * (10 ^ (r + 2) - 1)) :
    (∃ r : ℕ, (∃ t m : ℕ, m < 10 ^ t ∧ n = (11 * (10 ^ (r + 2) - 1)) * 10 ^ t + m) ∧
        n % 10 ^ (r + 4) = 11 * (10 ^ (r + 2) - 1)) ∧
      ∀ r : ℕ, (∃ t m : ℕ, m < 10 ^ t ∧ n = (11 * (10 ^ (r + 2) - 1)) * 10 ^ t + m) →
        n % 10 ^ (r + 4) = 11 * (10 ^ (r + 2) - 1) →
        (r = 0 → (∃ t m : ℕ, m < 10 ^ t ∧ Nat.reverseDigits 10 (11 * n) = 97 * 10 ^ t + m) ∧
            Nat.reverseDigits 10 (11 * n) % 100 = 11) ∧
        (1 ≤ r → (∃ t m : ℕ,
            m < 10 ^ t ∧ Nat.reverseDigits 10 ((10 ^ (r + 1) + 1) * n) =
            (99 * 10 ^ r - 2) * 10 ^ t + m) ∧
            Nat.reverseDigits 10 ((10 ^ (r + 1) + 1) * n) % 10 ^ (r + 2) = 11) :=
  reverseDivisor_nine_blocks n h9 hpos

end MathlibExt.NumberTheory.Digits.ReverseDivisorWanted
