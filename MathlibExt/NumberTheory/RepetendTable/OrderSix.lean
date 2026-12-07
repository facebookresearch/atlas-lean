/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.RepetendTable.DigitDifference
import MathlibExt.NumberTheory.RepetendTable.LastDigit

/-!
# Order-six residues and repetend columns

An element of order six modulo a positive power of a prime congruent to one modulo six
differs from zero, one, minus one, two and the inverse of two.

For the same prime `p`, `k ≥ 1` and `t ∈ {1, 2}`, columns zero and five of the order-six
repetend table of `1 / (t * p ^ k)` differ. Cauchy's theorem provides a unit of order three;
multiplying it by `-1` gives a row of order six, so the nonzero last digit distinguishes
column five from the all-zero first column.

For such a prime power `q`, a natural base `b < n` of order six modulo `n = q` or `n = 2 * q`
has cube congruent to `−1` modulo `n`. Its square is congruent to `b − 1` modulo `q`.
For the doubled modulus, the odd representative of that square is obtained by adding or
subtracting `q` according to whether `b < q`. The remaining residues and product identities
follow from the cube and square formulas.

## References

* R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*,
  INTEGERS 25 (2025), Article A26, Lemma 16 (p. 24), Lemma 25 (p. 36),
  Lemma 35 (pp. 39–40), and Lemma 37 (p. 40).
  https://math.colgate.edu/~integers/z26/z26.pdf
* The quadratic identity modulo the prime power uses `sub_sq_eq_one_of_orderOf_eq_six` from
  `MathlibExt.NumberTheory.RepetendTable.DigitDifference`.
-/

public section

namespace MetaMathlibExt

/-- **Order-six elements modulo a power of a prime congruent to $1$ mod $6$.** Let $p$ be a prime
with $p \equiv 1 \pmod 6$, let $k \ge 1$ and put $n = p^k$. If $b \in \mathbb{Z}/n\mathbb{Z}$ has
multiplicative order $6$, then $b \ne 0$, $2b \ne 1$, $b \ne 1$, $b \ne -1$ and $b \ne 2$ in
$\mathbb{Z}/n\mathbb{Z}$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 16 (`integers-2025-A26-lem-16`). -/
theorem orderOf_eq_six_ne_small_residues (p k : ℕ) (hp : p.Prime) (hp6 : p % 6 = 1)
    (hk : 0 < k) (b : ZMod (p ^ k))
    (hb : orderOf b = 6) :
    b ≠ 0 ∧ 2 * b ≠ 1 ∧ b ≠ 1 ∧ b ≠ -1 ∧ b ≠ 2 := by
  have : Fact (1 < p ^ k) := ⟨one_lt_pow₀ hp.one_lt hk.ne'⟩
  obtain ⟨hb6, hmin⟩ := (orderOf_eq_iff (by decide : 0 < 6)).mp hb
  have hb3 := hmin 3 (by decide) (by decide)
  -- Since 9 is a unit, we can cancel it from 2 ^ 6 - 1 = 9 * (2 ^ 3 - 1).
  have h9 : IsUnit (9 : ZMod (p ^ k)) :=
    (ZMod.isUnit_iff_coprime 9 _).mpr (Nat.coprime_pow_primes 2 k (by decide : Nat.Prime 3) hp
      (by omega))
  have cube_of_six (h : (2 : ZMod (p ^ k)) ^ 6 = 1) : (2 : ZMod (p ^ k)) ^ 3 = 1 := by
    apply h9.mul_left_cancel
    linear_combination h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    simp at hb
  · intro h
    have hpow (m : ℕ) : (2 : ZMod (p ^ k)) ^ m * b ^ m = 1 := by
      rw [← mul_pow, h, one_pow]
    have h2 := cube_of_six (by simpa [hb6] using hpow 6)
    exact hb3 (by simpa [h2] using hpow 3)
  · rintro rfl
    simp at hb
  · rintro rfl
    exact hmin 2 (by decide) (by decide) (by simp)
  · rintro rfl
    exact hb3 (cube_of_six hb6)

/-- **Columns $0$ and $5$ of the order-$6$ repetend table of $t p^k$ differ.** Let $p$ be a prime
with $p \equiv 1 \pmod 6$, let $k \ge 1$ and $t \in \{1, 2\}$, and put $n = t p^k$. Let the rows be
the integers $b$ with $1 \le b < n$, $\gcd(b, n) = 1$ and multiplicative order $6$ modulo $n$, and
let column $j$ be the multiset of the digits $\lfloor b^{j+1}/n \rfloor \bmod b$ over these rows.
Then columns $0$ and $5$ are different.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 37 (`integers-2025-A26-lem-37`). -/
theorem repetend_column_zero_ne_five (p k t : ℕ) (hp : p.Prime) (hp6 : p % 6 = 1)
    (hk : 0 < k) (ht : t = 1 ∨ t = 2) :
    let n := t * p ^ k
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 6
    (B.val.map fun b => b ^ (0 + 1) / n % b) ≠ B.val.map fun b => b ^ (5 + 1) / n % b := by
  intro n B hmatch
  have hpq : p ≤ p ^ k := by
    simpa using (Nat.pow_le_pow_right hp.pos (show 1 ≤ k from hk))
  have hn : 2 < n := by
    have hq : p ^ k ≤ n := Nat.le_mul_of_pos_left _ (by omega)
    have := hp.two_le
    omega
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hφ : 3 ∣ (p ^ k).totient := by
    rw [Nat.totient_prime_pow hp hk]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega : (p - 1) % 3 = 0)) _
  have hφn : 3 ∣ n.totient := by
    rcases ht with rfl | rfl
    · simpa [n] using hφ
    · have hcop : Nat.Coprime 2 (p ^ k) := by
        simpa using Nat.coprime_pow_primes 1 k (by decide : Nat.Prime 2) hp (by omega)
      simpa only [n, Nat.totient_mul hcop] using dvd_mul_of_dvd_right hφ (Nat.totient 2)
  rw [← ZMod.card_units_eq_totient n] at hφn
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod n)ˣ) 3 hφn
  have hneg : orderOf (-1 : (ZMod n)ˣ) = 2 := by
    rw [Units.orderOf_neg_one, ZMod.ringChar_zmod_n, ite_eq_right (by omega)]
  have hcomm : Commute u (-1 : (ZMod n)ˣ) := mul_comm _ _
  let v := u * (-1 : (ZMod n)ˣ)
  have hv : orderOf v = 6 := by
    have hc : Nat.Coprime (orderOf u) (orderOf (-1 : (ZMod n)ˣ)) := by
      rw [hu, hneg]
      decide
    simpa only [hu, hneg] using hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hc
  let b := (v : ZMod n).val
  have hbn : b < n := ZMod.val_lt _
  have hcop : Nat.Coprime b n := ZMod.val_coe_unit_coprime v
  have hbo : orderOf (b : ZMod n) = 6 := by
    rw [ZMod.natCast_zmod_val, orderOf_units, hv]
  have hb : 2 ≤ b := by
    by_contra! h
    have : b = 0 ∨ b = 1 := by omega
    rcases this with h | h <;> simp [h] at hbo
  have hbB : b ∈ B :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hbn⟩, hcop, hbo⟩
  have hlast : b ^ (5 + 1) / n % b ≠ 0 := by
    simpa only [hbo] using repetend_last_digit_ne_zero n b (by omega) hb hcop
  have hmem : b ^ (5 + 1) / n % b ∈ B.val.map (fun a => a ^ (5 + 1) / n % a) :=
    Multiset.mem_map.mpr ⟨b, hbB, rfl⟩
  rw [← hmatch] at hmem
  obtain ⟨a, ha, hval⟩ := Multiset.mem_map.mp hmem
  have ha' : a < n := (Finset.mem_Ico.mp (Finset.mem_filter.mp (show a ∈ B from ha)).1).2
  exact hlast (by simpa [Nat.div_eq_of_lt ha'] using hval.symm)

/-- **Powers of a base of order $6$ modulo $tp^k$.** Let $p$ be a prime with $p \equiv 1 \pmod 6$,
let $k \ge 1$ and $t \in \{1, 2\}$ be natural numbers, and put $n = tp^k$. Let $b_1 < n$ be a
natural number whose multiplicative order modulo $n$ is $6$, write $b_m = b_1^m \bmod n$, and put
$H = 0$ if $t = 1$, $H = p^k$ if $t = 2$ and $b_1 < p^k$, and $H = -p^k$ if $t = 2$ and
$b_1 \ge p^k$. Then $b_2 = b_1 - 1 + H$, $b_3 = n - 1$, $b_4 = n - b_1$ and
$b_5 = n - b_1 + 1 - H$, and there is an integer $u$ with $b_1^2 = un + b_1 - 1 + H$,
$b_2^2 = un - b_1 + (H + 2b_1 - 1)H$ and $b_1 b_2 = un - 1 + (b_1 + 1)H$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 35 (`integers-2025-A26-lem-35`). -/
public theorem pow_mod_eqs_of_orderOf_eq_six (p k t b₁ : ℕ) (hp : p.Prime) (hp6 : p % 6 = 1)
    (hk : 0 < k) (ht : t = 1 ∨ t = 2) (hb₁ : b₁ < t * p ^ k)
    (hb : orderOf (b₁ : ZMod (t * p ^ k)) = 6) :
    let n := t * p ^ k
    let H : ℤ := if t = 1 then 0 else if b₁ < p ^ k then (p ^ k : ℕ) else -((p ^ k : ℕ) : ℤ)
    let c : ℕ → ℤ := fun j => ((b₁ ^ j % n : ℕ) : ℤ)
    ∃ u : ℤ, c 2 = b₁ - 1 + H ∧ c 3 = n - 1 ∧ c 4 = n - b₁ ∧ c 5 = n - b₁ + 1 - H ∧
      (b₁ : ℤ) ^ 2 = u * n + b₁ - 1 + H ∧ c 2 ^ 2 = u * n - b₁ + (H + 2 * b₁ - 1) * H ∧
      b₁ * c 2 = u * n - 1 + (b₁ + 1) * H := by
  let q := p ^ k
  intro n H c
  have hpgt : 6 < p := by have := hp.two_le; omega
  have hq : 1 < q := Nat.one_lt_pow hk.ne' hp.one_lt
  have hn : 1 < n := by rcases ht with h | h <;> simp [n, q, h] at hq ⊢ <;> omega
  have : NeZero n := ⟨by omega⟩
  have hcop : t.Coprime q := by
    rcases ht with rfl | rfl
    · exact Nat.coprime_one_left _
    · exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ p)).pow_right _
  -- Use the two reductions to compare residues modulo the product.
  have lift {x y : ℤ} (h₁ : (x : ZMod t) = (y : ZMod t))
      (h₂ : (x : ZMod q) = (y : ZMod q)) : (x : ZMod n) = (y : ZMod n) := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
    have h := Int.modEq_and_modEq_iff_modEq_mul
      (a := x) (b := y) (m := (t : ℤ)) (n := (q : ℤ))
      (by simpa only [Int.natAbs_natCast] using hcop)
    simpa only [n, q, Nat.cast_mul] using h.mp
      ⟨(ZMod.intCast_eq_intCast_iff _ _ _).mp h₁, (ZMod.intCast_eq_intCast_iff _ _ _).mp h₂⟩
  have hb6 : (b₁ : ZMod n) ^ 6 = 1 := hb ▸ pow_orderOf_eq_one _
  have hbT : (b₁ : ZMod t) = 1 := by
    have h := congrArg (ZMod.castHom (dvd_mul_right t q) (ZMod t)) hb6
    simp only [map_pow, map_natCast, map_one] at h
    rcases ht with rfl | rfl
    · exact Subsingleton.elim _ _
    · exact (by decide : ∀ x : ZMod 2, x ^ 6 = 1 → x = 1) _ h
  have hbq : orderOf (b₁ : ZMod q) = 6 := by
    refine (orderOf_eq_iff (by decide : 0 < 6)).mpr ⟨?_, ?_⟩
    · have h := congrArg (ZMod.castHom (dvd_mul_left q t) (ZMod q)) hb6
      simpa only [map_pow, map_natCast, map_one] using h
    · intro m hm hml h
      apply ((orderOf_eq_iff (by decide : 0 < 6)).mp hb).2 m hm hml
      have hl := lift (x := (b₁ : ℤ) ^ m) (y := 1)
      push_cast at hl
      exact hl (by rw [hbT, one_pow]) h
  obtain ⟨hbq0, _, hbq1, _, _⟩ := orderOf_eq_six_ne_small_residues p k hp hp6 hk _ hbq
  have hB : 1 < b₁ := by
    by_contra! h
    obtain h | h : b₁ = 0 ∨ b₁ = 1 := by omega
    · exact hbq0 (by simp [h])
    · exact hbq1 (by simp [h])
  let b : ZMod q := b₁
  have hsq : b ^ 2 = b - 1 := by
    linear_combination -sub_sq_eq_one_of_orderOf_eq_six hp (by omega) hk hbq
  have hcube : b ^ 3 = -1 := by
    linear_combination (b + 1) * hsq
  let d : ℤ := b₁ - 1 + H
  have hbounds : 0 < d ∧ d < n := by
    rcases ht with rfl | rfl
    · simp only [d, H, ite_true, add_zero, n, one_mul]
      change b₁ < 1 * q at hb₁
      omega
    · change b₁ < 2 * q at hb₁
      by_cases h : b₁ < p ^ k
      · have hd : d = (b₁ : ℤ) - 1 + q := by
          simp only [d, H, Nat.reduceEqDiff, ite_false, ite_eq_left h, q]
        rw [hd]
        change _ ∧ _ < ((2 * q : ℕ) : ℤ)
        omega
      · have hd : d = (b₁ : ℤ) - 1 - q := by
          simp only [d, H, Nat.reduceEqDiff, ite_false, ite_eq_right h, sub_eq_add_neg, q]
        rw [hd]
        change _ ∧ _ < ((2 * q : ℕ) : ℤ)
        have hoddB : b₁ % 2 = 1 := by
          simpa only [ZMod.val_natCast, ZMod.val_one] using congrArg ZMod.val hbT
        have hoddQ : q % 2 = 1 := Nat.odd_iff.mp ((hp.odd_of_ne_two (by omega)).pow (n := k))
        have hne : b₁ ≠ q := by
          intro heq
          exact hbq0 (by rw [heq, ZMod.natCast_self])
        omega
  have hHq : (H : ZMod q) = 0 := by
    dsimp only [H]
    split_ifs <;> simp only [Int.cast_zero, Int.cast_natCast, Int.cast_neg, ZMod.natCast_self,
      neg_zero]
  have hdT : (d : ZMod t) = 1 := by
    rcases ht with rfl | rfl
    · exact Subsingleton.elim _ _
    · have hodd : (q : ZMod 2) = 1 := by
        apply (ZMod.natCast_eq_natCast_iff q 1 2).mpr
        exact Nat.odd_iff.mp ((hp.odd_of_ne_two (by omega)).pow (n := k))
      have hneg : -(1 : ZMod 2) = 1 := by decide
      by_cases h : b₁ < p ^ k
      · simpa only [d, H, Nat.reduceEqDiff, ite_false, ite_eq_left h, Int.cast_add,
          Int.cast_sub, Int.cast_one, Int.cast_natCast, hbT, sub_self, zero_add] using hodd
      · simp only [d, H, Nat.reduceEqDiff, ite_false, ite_eq_right h, Int.cast_add,
          Int.cast_sub, Int.cast_one, Int.cast_natCast, Int.cast_neg, hbT, sub_self, zero_add]
        change -(q : ZMod 2) = 1
        rw [hodd, hneg]
  have htwo : (b₁ : ZMod n) ^ 2 = (d : ZMod n) := by
    have hl := lift (x := (b₁ : ℤ) ^ 2) (y := d)
    push_cast at hl
    apply hl
    · rw [hbT, one_pow, hdT]
    · simpa only [d, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one, hHq, add_zero]
        using hsq
  have hthree : (b₁ : ZMod n) ^ 3 = -1 := by
    have hl := lift (x := (b₁ : ℤ) ^ 3) (y := -1)
    push_cast at hl
    apply hl
    · rw [hbT, one_pow]
      rcases ht with rfl | rfl
      · exact Subsingleton.elim _ _
      · decide
    · exact hcube
  have value (m : ℕ) (v : ℤ) (h₀ : 0 ≤ v) (h₁ : v < n)
      (hv : (b₁ : ZMod n) ^ m = (v : ZMod n)) : c m = v := by
    have h := congrArg (fun x : ZMod n => (x.val : ℤ)) hv
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_intCast, Int.emod_eq_of_lt h₀ h₁] at h
    exact h
  have complement (m : ℕ) (v : ℤ) (h₀ : 0 < v) (h₁ : v < n)
      (hv : (b₁ : ZMod n) ^ m = (v : ZMod n)) : c (3 + m) = n - v := by
    apply value _ _ (by omega) (by omega)
    rw [pow_add, hthree, hv, Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, zero_sub, neg_mul,
      one_mul]
  have hc₂ : c 2 = d := value _ _ hbounds.1.le hbounds.2 htwo
  have hc₃ : c 3 = n - 1 := by simpa using complement 0 1 (by decide) (by omega) (by simp)
  have hc₄ : c 4 = n - b₁ := complement 1 b₁ (by omega) (by omega) (by simp)
  have hc₅ : c 5 = n - d := complement 2 d hbounds.1 hbounds.2 htwo
  let u : ℤ := (b₁ ^ 2 / n : ℕ)
  have hu : (b₁ : ℤ) ^ 2 = u * n + b₁ - 1 + H := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) (Nat.mod_add_div (b₁ ^ 2) n)
    push_cast at h
    change c 2 + (n : ℤ) * u = (b₁ : ℤ) ^ 2 at h
    rw [hc₂] at h
    dsimp only [d] at h
    linear_combination -h
  refine ⟨u, hc₂, hc₃, hc₄, ?_, hu, ?_, ?_⟩
  · rw [hc₅]; dsimp only [d]; ring
  · rw [hc₂]; dsimp only [d]; linear_combination hu
  · rw [hc₂]; dsimp only [d]; linear_combination hu

/-- **Relations among the powers $B^{zp^j} \bmod p^i$ for a base of order $6p^j$.** Let $p$ be a
prime with $p \equiv 1 \pmod 6$, let $i$ and $j$ be natural numbers, put $n = p^i$ and $Q = p^j$,
and let $B$ be a natural number whose multiplicative order modulo $n$ is $6Q$. Write
$B_z = B^z \bmod n$. Then $B_{2Q} = B_Q - 1$, $B_{4Q} = B_{5Q} - 1$, $B_Q + B_{5Q} = n + 1$ and
$B_{3Q} = n - 1$; moreover $Q^2 \equiv Q \pmod{6Q}$.

Since $B^{6Q} \equiv 1 \pmod n$, the residues $B_{5Q}$ and $B_{4Q}$ are those of $B^{-Q}$ and
$B^{-2Q}$. The paper assumes $j \ge 1$ and $i \ge 2j$; these are not needed here.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 13 (`integers-2025-A26-lem-13`). -/
public theorem pow_mod_relations_of_orderOf_eq_six_mul (p i j B : ℕ) (hp : p.Prime)
    (hp6 : p % 6 = 1)
    (hB : orderOf (B : ZMod (p ^ i)) = 6 * p ^ j) :
    let n := p ^ i
    let Q := p ^ j
    B ^ (2 * Q) % n = B ^ Q % n - 1 ∧ B ^ (4 * Q) % n = B ^ (5 * Q) % n - 1 ∧
      B ^ Q % n + B ^ (5 * Q) % n = n + 1 ∧ B ^ (3 * Q) % n = n - 1 ∧ Q ^ 2 ≡ Q [MOD 6 * Q] := by
  intro n Q
  have hQ : 0 < Q := pow_pos hp.pos j
  have hi : 0 < i := by
    by_contra! h
    have hi₀ : i = 0 := by omega
    subst i
    rw [pow_zero, Subsingleton.elim (B : ZMod 1) 1, orderOf_one] at hB
    omega
  have hn : 0 < n := pow_pos hp.pos i
  change orderOf (B : ZMod n) = 6 * Q at hB
  let b := B ^ Q % n
  have hblt : b < n := Nat.mod_lt _ hn
  have hb : orderOf (b : ZMod n) = 6 := by
    dsimp only [b]
    rw [ZMod.natCast_mod, Nat.cast_pow,
      orderOf_pow_of_dvd hQ.ne' (by rw [hB]; exact dvd_mul_left _ _), hB,
      Nat.mul_comm 6, Nat.mul_div_cancel_left _ hQ]
  have hb' : orderOf (b : ZMod (1 * p ^ i)) = 6 := by
    simpa only [one_mul] using hb
  -- Taking the Q-th power gives an order-six base without changing the modulus.
  obtain ⟨_, h₂, h₃, h₄, h₅, _⟩ := pow_mod_eqs_of_orderOf_eq_six p i 1 b hp hp6 hi
    (Or.inl rfl) (by simpa only [one_mul] using hblt) hb'
  simp only [one_mul, if_pos rfl, add_zero, sub_zero] at h₂ h₃ h₄ h₅
  have hrem (k : ℕ) : b ^ k % n = B ^ (k * Q) % n := by
    dsimp only [b]
    rw [← Nat.pow_mod, ← pow_mul, Nat.mul_comm Q k]
  rw [hrem 2] at h₂
  rw [hrem 3] at h₃
  rw [hrem 4] at h₄
  rw [hrem 5] at h₅
  change B ^ (2 * Q) % n = b - 1 ∧ B ^ (4 * Q) % n = B ^ (5 * Q) % n - 1 ∧
    b + B ^ (5 * Q) % n = n + 1 ∧ B ^ (3 * Q) % n = n - 1 ∧ Q ^ 2 ≡ Q [MOD 6 * Q]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  have hpmod : p ≡ 1 [MOD 6] := hp6
  have hQmod : Q ≡ 1 [MOD 6] := by simpa only [one_pow] using hpmod.pow j
  simpa only [pow_two, one_mul] using hQmod.mul_right' Q

end MetaMathlibExt
