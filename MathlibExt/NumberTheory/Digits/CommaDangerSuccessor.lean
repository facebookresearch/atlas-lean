/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CommaSequence

/-!
# Comma successors near a power of the base

For a base `c ≥ 2` and exponent `k ≥ 3`, the comma candidates from an integer in
`[c^k - c², c^k)` have leading digit `c - 1` below `c^k` and `1` at or above it.
These two possibilities give a test for the comma successor in this interval.

## References

* Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other Bases*,
  Journal of Integer Sequences 28 (2025), Article 25.5.5, §3.2 (Lemma 6) and §4 (Lemma 14).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Dougherty/dough3.html
* Éric Angelini, Michael S. Branicky, Giovanni Resta, N. J. A. Sloane, and David W. Wilson,
  *The Comma Sequence: A Simple Sequence With Bizarre Properties*, The Fibonacci Quarterly
  62 (2024), 215–232, §5 (the comma rule near powers of the base).
* `MathlibExt.NumberTheory.Digits.CommaTerminal`, `isCommaTerminal_iff_digits`, uses the same
  candidate-window viewpoint for terminal values.
-/

namespace MetaMathlibExt

/-- **Comma successors in a danger interval.** For `c ≥ 2`, `k ≥ 3` and `c^k - c² ≤ n < c^k`,
a successor `m` adds `c * (n % c)` and the digit `c - 1` if `m < c^k`, or the digit `1`
if `c^k ≤ m`. Each of these equations gives the successor when its accompanying bound holds. -/
public theorem isCommaSucc_iff_near_pow {c k n m : ℕ} (hc : 2 ≤ c) (hk : 3 ≤ k)
    (hlo : c ^ k - c ^ 2 ≤ n) (hhi : n < c ^ k) :
    IsCommaSucc c n m ↔
      (m = n + c * (n % c) + (c - 1) ∧ m < c ^ k) ∨
      (m = n + c * (n % c) + 1 ∧ c ^ k ≤ m) := by
  let p := c ^ (k - 1)
  let a := n + c * (n % c)
  have hc0 : 0 < c := by omega
  have hp : c ^ 2 ≤ p := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow : c ^ k = c * p := by
    dsimp only [p]
    have hidx : (k - 1).succ = k := by omega
    rw [← Nat.pow_succ' (m := c) (n := k - 1), hidx]
  have hlast : (c - 1) * p ≤ n := by
    rw [Nat.sub_one_mul, ← hpow]
    omega
  have hple : p ≤ (c - 1) * p := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right p (show 1 ≤ c - 1 by omega)
  have hpa : p ≤ a := (hple.trans hlast).trans (Nat.le_add_right _ _)
  have haPos : 0 < a := (Nat.pow_pos_iff.mpr (Or.inl hc0) : 0 < p).trans_le hpa
  have hbelow (y : ℕ) (hy : a + y < c ^ k) : commaMsd c (a + y) = c - 1 := by
    have hlog : Nat.log c (a + y) = k - 1 :=
      Nat.log_eq_of_pow_le_of_lt_pow (hpa.trans (Nat.le_add_right _ _)) (by
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)])
    rw [commaMsd, hlog]
    apply Nat.div_eq_of_lt_le
    · exact hlast.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    · rwa [Nat.sub_add_cancel (by omega : 1 ≤ c), ← hpow]
  have habove (y : ℕ) (hy : y < c) (h : c ^ k ≤ a + y) : commaMsd c (a + y) = 1 := by
    have hd : (n % c) * c + y < c * c + 0 :=
      (Nat.mul_add_lt_iff_of_lt hy hc0).2 (Or.inl (Nat.mod_lt _ hc0))
    have hdy : c * (n % c) + y < c ^ 2 := by
      simpa only [Nat.mul_comm c (n % c), Nat.pow_two, Nat.add_zero] using hd
    have hsq : c ^ 2 ≤ c ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt : a + y < 2 * c ^ k := by dsimp only [a]; omega
    have hnext : a + y < c ^ (k + 1) := by
      rw [Nat.pow_succ']
      exact hlt.trans_le (Nat.mul_le_mul_right _ hc)
    rw [commaMsd, Nat.log_eq_of_pow_le_of_lt_pow h hnext]
    exact Nat.div_eq_of_lt_le (by simpa only [Nat.one_mul] using h) hlt
  have hcand (y : Fin c) : IsCommaCandidate c n y ↔
      (y.val = c - 1 ∧ a + y.val < c ^ k) ∨ (y.val = 1 ∧ c ^ k ≤ a + y.val) := by
    change (0 < a + y.val ∧ commaMsd c (a + y.val) = y.val) ↔ _
    have hpos : 0 < a + y.val := haPos.trans_le (Nat.le_add_right _ _)
    by_cases ht : a + y.val < c ^ k
    · rw [hbelow _ ht]
      omega
    · rw [habove _ y.isLt (by omega)]
      omega
  constructor
  · rintro ⟨y, hy, rfl, _⟩
    rcases (hcand y).1 hy with ⟨he, ht⟩ | ⟨he, ht⟩
    · exact Or.inl ⟨by rw [he], ht⟩
    · exact Or.inr ⟨by rw [he], ht⟩
  · rintro (⟨rfl, ht⟩ | ⟨rfl, ht⟩)
    · refine ⟨⟨c - 1, by omega⟩, (hcand _).2 (Or.inl ⟨rfl, ht⟩), rfl, ?_⟩
      intro y hy hycand
      have := (hcand y).1 hycand
      change y.val < c - 1 at hy
      change a + (c - 1) < c ^ k at ht
      omega
    · refine ⟨⟨1, by omega⟩, (hcand _).2 (Or.inr ⟨rfl, ht⟩), rfl, ?_⟩
      intro y hy hycand
      have := (hcand y).1 hycand
      change y.val < 1 at hy
      omega

end MetaMathlibExt
