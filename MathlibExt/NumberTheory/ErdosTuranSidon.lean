/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.Combinatorics.Additive.Sidon
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The integer Sidon construction of Erdős and Turán

The stride $2p$ separates sums of indices from sums of their quadratic residues without a
carry. The two indices in an equal pair sum then have the same sum and product over the prime
field, and hence agree as an unordered pair.

## References

* K. O'Bryant, *A Complete Annotated Bibliography of Work Related to Sidon Sequences*,
  [arXiv:math/0407117v1](https://arxiv.org/abs/math/0407117v1), §3.5, pp. 7–8.
-/

namespace MathlibExt.NumberTheory

open Finset

/-- **Erdős–Turán quadratic-residue construction.** For a parameter $p$ the integer set consists
of $2pk+(k^2\bmod p)$ for $1\le k<p$, using least nonnegative residues.

Source: K. O'Bryant, *A Complete Annotated Bibliography of Work Related to Sidon Sequences*,
§3.5, pp. 7–8, [arXiv:math/0407117v1](https://arxiv.org/abs/math/0407117v1), giving the
Erdős–Turán construction for prime $p$. -/
@[expose] public def erdosTuranSidonSet (p : ℕ) : Finset ℕ :=
  (Ico 1 p).image fun k ↦ 2 * p * k + k ^ 2 % p

private lemma index_and_residues {p a b c d : ℕ} (hp : 0 < p)
    (he : 2 * p * a + a ^ 2 % p + (2 * p * b + b ^ 2 % p) =
      2 * p * c + c ^ 2 % p + (2 * p * d + d ^ 2 % p)) :
    a + b = c + d ∧ a ^ 2 % p + b ^ 2 % p = c ^ 2 % p + d ^ 2 % p := by
  have hinner (u v : ℕ) : u ^ 2 % p + v ^ 2 % p < 2 * p := by
    have := Nat.mod_lt (u ^ 2) hp; have := Nat.mod_lt (v ^ 2) hp; omega
  have h : 2 * p * (a + b) + (a ^ 2 % p + b ^ 2 % p) =
      2 * p * (c + d) + (c ^ 2 % p + d ^ 2 % p) := by
    linarith only [he]
  have hsum := congrArg (· / (2 * p)) h
  simp only [Nat.mul_add_div (by omega : 0 < 2 * p), Nat.div_eq_of_lt (hinner _ _),
    add_zero] at hsum
  exact ⟨hsum, Nat.add_left_cancel (hsum ▸ h)⟩

private lemma unordered_indices {p a b c d : ℕ} (hp : p.Prime) (ha : a ∈ Ico 1 p)
    (hb : b ∈ Ico 1 p) (hc : c ∈ Ico 1 p) (hd : d ∈ Ico 1 p) (h : a + b = c + d)
    (hr : a ^ 2 % p + b ^ 2 % p = c ^ 2 % p + d ^ 2 % p) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  obtain ⟨ha₁, ha₂⟩ := mem_Ico.mp ha; obtain ⟨hb₁, hb₂⟩ := mem_Ico.mp hb
  obtain ⟨hc₁, hc₂⟩ := mem_Ico.mp hc; obtain ⟨hd₁, hd₂⟩ := mem_Ico.mp hd
  by_cases hp2 : p = 2
  · omega
  let : Fact p.Prime := ⟨hp⟩
  have hz2 : (2 : ZMod p) ≠ 0 := by
    intro he
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp he
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
  have hz : (a : ZMod p) + b = c + d := by
    simpa only [Nat.cast_add] using congrArg (fun n : ℕ ↦ (n : ZMod p)) h
  have sq := congrArg (fun n : ℕ ↦ (n : ZMod p)) hr
  simp only [Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow] at sq
  have hpz : (a : ZMod p) * b = c * d := by
    apply mul_left_cancel₀ hz2
    linear_combination ((a : ZMod p) + b + c + d) * hz - sq
  have hroot : ((a : ZMod p) - c) * (a - d) = 0 := by linear_combination (a : ZMod p) * hz - hpz
  have lift (u v : ℕ) (hu : u < p) (hv : v < p) (h : (u : ZMod p) = v) : u = v := by
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using congrArg ZMod.val h
  rcases mul_eq_zero.mp hroot with h₁ | h₂
  · have := lift a c ha₂ hc₂ (sub_eq_zero.mp h₁); omega
  · have := lift a d ha₂ hd₂ (sub_eq_zero.mp h₂); omega

/-- **Sidon property and size of the Erdős–Turán set.** For each prime $p$ the quadratic-residue
construction gives a Sidon set of $p-1$ integers in $[2p+1,2p(p-1)+1]$.

Source: K. O'Bryant, *A Complete Annotated Bibliography of Work Related to Sidon Sequences*,
§3.5, pp. 7–8, [arXiv:math/0407117v1](https://arxiv.org/abs/math/0407117v1), reporting the
Erdős–Turán construction (Sidon property and interval); the count $p-1$ is derived here. -/
public theorem erdosTuranSidonSet_spec (p : ℕ) (hp : p.Prime) :
    (erdosTuranSidonSet p : Set ℕ).IsSidon ∧ (erdosTuranSidonSet p).card = p - 1 ∧
      erdosTuranSidonSet p ⊆ Icc (2 * p + 1) (2 * p * (p - 1) + 1) := by
  let f (k : ℕ) := 2 * p * k + k ^ 2 % p
  have hmono : StrictMono f := by
    intro i j hij
    have := Nat.mod_lt (i ^ 2) hp.pos
    have := Nat.mul_le_mul_left (2 * p) (show i + 1 ≤ j by omega)
    rw [Nat.mul_succ] at this
    dsimp [f]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb c hc d hd he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha; obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hc; obtain ⟨l, hl, rfl⟩ := mem_image.mp hd
    obtain ⟨hs, hr⟩ := index_and_residues hp.pos he
    rcases unordered_indices hp hi hj hk hl hs hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · change ((Ico 1 p).image f).card = _
    rw [card_image_of_injective _ hmono.injective, Nat.card_Ico]
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx; obtain ⟨hk1, hkp⟩ := mem_Ico.mp hk
    have hp2 := hp.two_le
    have hlast : (p - 1) ^ 2 % p = 1 := by
      let z := p - 1
      have H : z + 1 = p := by dsimp [z]; omega
      have he : z ^ 2 = p * (z - 1) + 1 := by
        have hz : z - 1 + 1 = z := by omega
        nlinarith [congrArg (fun t : ℕ ↦ t * z) H, congrArg (fun t : ℕ ↦ p * t) hz]
      change z ^ 2 % p = 1; rw [he]; simp [Nat.mod_eq_of_lt hp.one_lt]
    apply mem_Icc.mpr
    have hlo : f 1 ≤ f k := hmono.monotone hk1
    have hhi : f k ≤ f (p - 1) := hmono.monotone (by omega)
    simpa [f, hlast, Nat.mod_eq_of_lt hp.one_lt] using And.intro hlo hhi

end MathlibExt.NumberTheory
