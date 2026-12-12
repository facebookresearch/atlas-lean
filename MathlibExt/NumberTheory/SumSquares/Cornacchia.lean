/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compute two squares by Cornacchia’s Euclidean descent

## References

* F. Morain and J.-L. Nicolas, [*On Cornacchia’s algorithm for solving the Diophantine equation $u^2+dv^2=m$*](https://www.lix.polytechnique.fr/Labo/Francois.Morain/Articles/cornac.pdf), September 1990, §5, Lemma 5.1 and Theorem 5.2, pp. 7–8.
-/

namespace SumSquares

/-- **Cornacchia's algorithm for two squares.** Given $m$ and a representative $t$ of a square
root of $-1$ modulo $m$, perform Euclidean divisions starting with $(m,t)$ until the first
remainder $r$ satisfying $r^2\le m$. Return $r$ and the corresponding convergent denominator.

Source: F. Morain and J.-L. Nicolas, [*On Cornacchia’s algorithm*](https://www.lix.polytechnique.fr/Labo/Francois.Morain/Articles/cornac.pdf),
§5, Lemma 5.1 and Theorem 5.2, pp. 7–8, specialized to $d=1$. -/
@[expose] public def cornacchiaTwoSquares (m t : ℕ) : ℕ × ℕ := go m t 0 1 where
  go (A a B b : ℕ) : ℕ × ℕ :=
    if m < a ^ 2 then go a (A % a) b (B + A / a * b) else (a, b)
  termination_by a
  decreasing_by
    apply Nat.mod_lt; apply Nat.pos_of_ne_zero; rintro rfl; simp_all

private theorem descend_spec (m A a B b : ℕ) (t : ZMod m) (hm : 1 < m) (hA : m < A ^ 2)
    (haA : a < A) (hb : 0 < b) (hdet : A * b + a * B = m) (ht : t ^ 2 = -1)
    (hcA : (A : ZMod m) = -t * B) (hca : (a : ZMod m) = t * b) :
    let z := cornacchiaTwoSquares.go m A a B b
    0 < z.1 ∧ 0 < z.2 ∧ z.1 ^ 2 + z.2 ^ 2 = m := by
  rw [cornacchiaTwoSquares.go]; split_ifs with h
  · have ha : 0 < a := by apply Nat.pos_of_ne_zero; rintro rfl; simp at h
    have hed := Nat.mod_add_div A a
    have hz := congrArg (fun x : ℕ ↦ (x : ZMod m)) hed
    push_cast at hz
    apply descend_spec m a (A % a) b (B + A / a * b) (-t) hm h
    · exact Nat.mod_lt _ ha
    · exact Nat.add_pos_right _ (Nat.mul_pos (Nat.div_pos haA.le ha) hb)
    · nlinarith [congrArg (· * b) hed]
    · simpa using ht
    · simpa using hca
    · push_cast; linear_combination hz + hcA - (A / a : ℕ) * hca
  · have hlt : b < A := by
      by_contra! H; nlinarith [Nat.mul_le_mul_left A H]
    have hs : b ^ 2 < m := by nlinarith [Nat.mul_lt_mul_of_pos_right hlt hb]
    have H : ((a : ZMod m) ^ 2 + (b : ZMod m) ^ 2) = 0 := by
      rw [hca, mul_pow, ht]; ring
    have hd : m ∣ a ^ 2 + b ^ 2 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact H)
    obtain ⟨k, hk⟩ := hd
    have hpos : 0 < a ^ 2 + b ^ 2 := by positivity
    have hk' : k = 1 := by
      by_contra! Hk
      by_cases h0 : k = 0
      · simp_all
      · have h2 : 2 ≤ k := by omega
        nlinarith [Nat.mul_le_mul_left m h2]
    subst k; simp only [mul_one] at hk
    have ha : 0 < a := by
      apply Nat.pos_of_ne_zero; rintro rfl; simp at hk; omega
    exact ⟨ha, hb, hk⟩
termination_by a
decreasing_by apply Nat.mod_lt; assumption

/-- **Correctness of the two-square descent.** If $m>1$, $t<m$ and $t^2\equiv-1\pmod m$,
Cornacchia's algorithm returns positive coordinates whose squares sum to $m$.

Source: F. Morain and J.-L. Nicolas, [*On Cornacchia’s algorithm*](https://www.lix.polytechnique.fr/Labo/Francois.Morain/Articles/cornac.pdf),
§5, Theorem 5.2, p. 8, case $d=1$. -/
public theorem cornacchiaTwoSquares_spec {m t : ℕ} (hm : 1 < m) (htm : t < m)
    (ht : (t : ZMod m) ^ 2 = -1) :
    let z := cornacchiaTwoSquares m t
    0 < z.1 ∧ 0 < z.2 ∧ z.1 ^ 2 + z.2 ^ 2 = m := by
  exact descend_spec m m t 0 1 t hm (by nlinarith) htm (by decide) (by simp) ht (by simp) (by simp)

end SumSquares
