/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.PolynomialLattice.Denominator
import Mathlib.Tactic

/-!
# Inverse of the prime-power parametrization
-/

public section
namespace PolynomialLattice

@[expose]
def selection (d : ℕ → ℕ) (p : Nat.Primes) (j : ℕ) : Bool :=
  let a := p.val ^ j
  let N := p.val ^ (j + 1)
  decide ((d a).factorization p + (d (N - a)).factorization p < (d N).factorization p)

lemma select_denom (s : Nat.Primes → ℕ → Bool) : selection (denominator s) = s := by
  funext ⟨p,hp⟩ j; unfold selection; simp only [valuation s hp]
  rw [bit_step hp]; cases h : s ⟨p,hp⟩ j <;> simp

private lemma select_read {d : ℕ → ℕ} (h : Admissible d) (p : Nat.Primes) (j : ℕ) :
    let a := p.val ^ j; let N := p.val ^ (j + 1)
    (d N).factorization p - ((d a).factorization p + (d (N - a)).factorization p) =
      if selection d p j then 1 else 0 := by
  intro a N
  have le : a ≤ N := Nat.pow_le_pow_right p.property.pos (by omega)
  have he : a + (N - a) = N := by omega
  have b := bounds h p.property a (N - a)
  rw [← count_carries p.property, one_carry p.property, Finset.card_singleton, he] at b
  change _ = if decide (_ < _) then _ else _
  by_cases ht : (d a).factorization p + (d (N - a)).factorization p < (d N).factorization p
  · rw [ite_eq_left (decide_eq_true ht)]; omega
  · rw [ite_eq_right (by simpa using ht)]; omega

lemma denom_select {d : ℕ → ℕ} (h : Admissible d) : denominator (selection d) = d := by
  funext n; apply Nat.factorization_inj (denom_pos _ _).ne' (h.pos n).ne'
  ext p; by_cases hp : p.Prime
  · rw [valuation _ hp]; let s := selection d ⟨p,hp⟩
    have e : mass p s = fun n => (d n).factorization p := by
      apply weight_ext hp
      · simp [mass, h.zero]
      · simp [mass, h.one, Nat.div_eq_of_lt hp.one_lt]
      · exact mass_bounds hp s
      · exact bounds h hp
      · intro j; rw [bit_step hp, Nat.add_sub_cancel_left, select_read h ⟨p,hp⟩ j]
    exact congrFun e n
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Independent prime-power bits classify the normalized Hopf denominator sequences.**
Positive sequences $d_n$ with $d_0=d_1=1$ and
$d_i d_j\mid d_{i+j}\mid\binom{i+j}{i}d_i d_j$ are in bijection with one independent bit
for every prime $p$ and positive power $p^k$. The corresponding $p$-valuation of $d_n$ is
$\sum_{k\text{ selected}}\lfloor n/p^k\rfloor$.

Source: Derived here for the classification posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 16, printed p. 292. -/
def parameters : (Nat.Primes → ℕ → Bool) ≃ {d : ℕ → ℕ // Admissible d} where
  toFun s := ⟨denominator s, admissible s⟩
  invFun d := selection d.val
  left_inv := select_denom
  right_inv d := Subtype.ext (denom_select d.property)

end PolynomialLattice
