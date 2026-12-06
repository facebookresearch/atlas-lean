/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.PolynomialHashing
public import CSLibExt.Crypto.SymmetricKey.CarterWegman

import Mathlib.Algebra.Field.ZMod

/-!
# Carter–Wegman MACs with polynomial hashing

Boneh and Shoup's polynomial hash `H_poly` is universal but not difference unpredictable: the
one-element messages `(a)` and `(a + 1)` hash to values that differ by `1` under every key.
Multiplying by the key repairs this. The hash `H_xpoly(k, m) = k * H_poly(k, m)` sends a message
`(a₁, …, a_v)` to `k ^ (v + 1) + a₁ * k ^ v + ⋯ + a_v * k`. Over a finite field `F`, the hashes of
two distinct messages of length at most `ℓ` differ by a given `δ` only at the roots of a nonzero
polynomial of degree at most `ℓ + 1`, so on such messages `H_xpoly` is an `(ℓ + 1) / |F|`-DUF.
For `F = ZMod p` this is Boneh and Shoup's Lemma 7.8, and for `F = GF(2ⁿ)` their Remark 7.4.
With a uniform pad it gives the `(ℓ + 1) / p`-PUF of equation (7.33), the hash of the
Carter–Wegman one-time MAC with a truly random pad.

## Main declarations

* `xpolyHash`: the hash `H_xpoly` of equation (7.23); `xpolyHash_eq_pow_add_sum` is its closed
  form.
* `xpolyHash_isDifferenceUnpredictable`: over a finite field `F`, `H_xpoly` on messages of length
  at most `ℓ` is an `(ℓ + 1) / |F|`-DUF.
* `xpolyHash_isDifferenceUnpredictable_zmod`: the case `F = ZMod p` for a prime `p`, Lemma 7.8.
* `padHash_xpolyHash_isPairwiseUnpredictable_zmod`: the padded hash of equation (7.33) is an
  `(ℓ + 1) / p`-PUF.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 7.4 (equation (7.23), Lemma 7.8 and Remark 7.4) and Section 7.6.2 (equation (7.33)).
-/

@[expose] public section

namespace Cslib.Crypto.CarterWegman

open Cslib.Crypto.PolynomialHashing

/-- Horner polynomial of a message. -/
private noncomputable def E {F : Type*} [CommRing F] (m : List F) :
    Polynomial F :=
  m.foldl (fun p a => p * Polynomial.X + Polynomial.C a) 1

/-- Appending a symbol multiplies by `X` and adds the symbol. -/
private theorem E_append_singleton {F : Type*} [CommRing F] (m : List F)
    (a : F) :
    E (m ++ [a]) = E m * Polynomial.X + Polynomial.C a := by
  simp [E, List.foldl_append]

/-- Evaluating `E m` recovers `polyHash`. -/
private theorem E_eval {F : Type*} [CommRing F] (k : F) (m : List F) :
    (E m).eval k = polyHash k m := by
  have hgen : ∀ (p : Polynomial F) (l : List F),
      (l.foldl (fun p a => p * Polynomial.X + Polynomial.C a) p).eval k =
        l.foldl (fun t a => t * k + a) (p.eval k) := by
    intro p l
    induction l generalizing p with
    | nil => simp
    | cons a rest ih =>
      simp only [List.foldl_cons]
      rw [ih]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C]
  simpa [E, polyHash] using hgen 1 m

/-- `E m` is monic of degree `m.length`. -/
private theorem E_monic_and_degree {F : Type*} [Field F] (m : List F) :
    (E m).Monic ∧ (E m).natDegree = m.length := by
  induction m using List.reverseRecOn with
  | nil =>
    constructor
    · simp [E]
    · simp [E]
  | append_singleton l a ih =>
    obtain ⟨hm, hd⟩ := ih
    have hne : E l ≠ 0 := hm.ne_zero
    have hXne : (Polynomial.X : Polynomial F) ≠ 0 := Polynomial.X_ne_zero
    have hmul_monic : (E l * Polynomial.X).Monic := hm.mul Polynomial.monic_X
    have hdeg_mul : (E l * Polynomial.X).natDegree = l.length + 1 := by
      rw [Polynomial.natDegree_mul hne hXne, hd, Polynomial.natDegree_X]
    have hlt : (Polynomial.C a).natDegree < (E l * Polynomial.X).natDegree := by
      rw [Polynomial.natDegree_C, hdeg_mul]
      omega
    have hmonic : (E l * Polynomial.X + Polynomial.C a).Monic :=
      hmul_monic.add_of_left (Polynomial.degree_lt_degree hlt)
    have hdeg : (E l * Polynomial.X + Polynomial.C a).natDegree = l.length + 1 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hdeg_mul]
    rw [E_append_singleton]
    constructor
    · exact hmonic
    · rw [hdeg, List.length_append, List.length_singleton]

/-- `E m` has degree `m.length`. -/
private theorem E_degree {F : Type*} [Field F] (m : List F) :
    (E m).natDegree = m.length :=
  (E_monic_and_degree m).2

/-- `E` is injective. -/
private theorem E_injective {F : Type*} [Field F] :
    Function.Injective (@E F _) := by
  have aux : ∀ (m1 m2 : List F), E m1 = E m2 → m1 = m2 := by
    intro m1
    induction m1 using List.reverseRecOn with
    | nil =>
      intro m2 h
      have hdeg : m2.length = 0 := by
        have h1 : (E m2).natDegree = (1 : Polynomial F).natDegree := by
          rw [← h]
          simp [E]
        rw [E_degree, Polynomial.natDegree_one] at h1
        exact h1
      have hm2 : m2 = [] := List.length_eq_zero_iff.mp hdeg
      simp [hm2]
    | append_singleton l1 a ih =>
      intro m2 h
      have hdeg1 : (E (l1 ++ [a])).natDegree = l1.length + 1 := by
        rw [E_degree, List.length_append, List.length_singleton]
      have hne2 : m2 ≠ [] := by
        intro hnil
        rw [hnil] at h
        have hdeg : (E ([] : List F)).natDegree = l1.length + 1 := by
          rw [← h, hdeg1]
        simp [E] at hdeg
      rcases List.eq_nil_or_concat' m2 with rfl | ⟨l2, b, rfl⟩
      · exact absurd rfl hne2
      · have heq : E l1 * Polynomial.X + Polynomial.C a =
            E l2 * Polynomial.X + Polynomial.C b := by
          rw [← E_append_singleton, ← E_append_singleton]
          exact h
        have hab : a = b := by
          have h0 := congrArg (fun p => Polynomial.eval 0 p) heq
          simpa [Polynomial.eval_add, Polynomial.eval_mul] using h0
        have hX : E l1 * Polynomial.X = E l2 * Polynomial.X := by
          have hCb : Polynomial.C a = Polynomial.C b := by rw [hab]
          rw [hCb] at heq
          exact add_right_cancel heq
        have hE12 : E l1 = E l2 :=
          mul_right_cancel₀ Polynomial.X_ne_zero hX
        have hl : l1 = l2 := ih l2 hE12
        simp [hl, hab]
  exact aux

/-- **The hash `H_xpoly`** (Boneh and Shoup, equation (7.23)). For a key `k` and a message
`m = (a₁, …, a_v)` over a commutative ring, `xpolyHash k m` is `k * polyHash k m`, the key times
the polynomial hash. Its value is `k ^ (v + 1) + a₁ * k ^ v + ⋯ + a_v * k`
(`xpolyHash_eq_pow_add_sum`); the empty message hashes to `k`. -/
def xpolyHash {F : Type*} [CommRing F] (k : F) (m : List F) : F :=
  k * polyHash k m

/-- The `H_xpoly` polynomial: `X` times the Horner polynomial. -/
private noncomputable def P {F : Type*} [CommRing F] (m : List F) :
    Polynomial F :=
  E m * Polynomial.X

/-- Evaluating `P m` recovers `xpolyHash`. -/
private theorem P_eval {F : Type*} [CommRing F] (k : F) (m : List F) :
    (P m).eval k = xpolyHash k m := by
  simp only [P, Polynomial.eval_mul, E_eval, Polynomial.eval_X, xpolyHash]
  exact mul_comm _ _

/-- `P m` has degree `m.length + 1`. -/
private theorem P_degree {F : Type*} [Field F] (m : List F) :
    (P m).natDegree = m.length + 1 := by
  have hne : E m ≠ 0 := (E_monic_and_degree m).1.ne_zero
  simp only [P, Polynomial.natDegree_mul hne Polynomial.X_ne_zero, E_degree,
    Polynomial.natDegree_X]

/-- `P m` vanishes at `0`: it has no constant term. -/
private theorem P_eval_zero {F : Type*} [CommRing F] (m : List F) :
    (P m).eval 0 = 0 := by
  simp [P, Polynomial.eval_mul, Polynomial.eval_X]

/-- `P` is injective. -/
private theorem P_injective {F : Type*} [Field F] :
    Function.Injective (@P F _) := by
  intro m₁ m₂ h
  have hX : E m₁ * Polynomial.X = E m₂ * Polynomial.X := h
  have hE : E m₁ = E m₂ := mul_right_cancel₀ Polynomial.X_ne_zero hX
  exact E_injective hE

/-- **Closed form of `H_xpoly`** (Boneh and Shoup, equation (7.23)). For a key `k` and a message
`m` of length `v`, `xpolyHash k m = k ^ (v + 1) + ∑ m[i] * k ^ (v - i)`, the sum over the
positions `i = 0, …, v - 1`; the first entry carries `k ^ v` and the last carries `k`. -/
theorem xpolyHash_eq_pow_add_sum {F : Type*} [CommRing F] (k : F) (m : List F) :
    xpolyHash k m = k ^ (m.length + 1) + ∑ i : Fin m.length, m[i] * k ^ (m.length - i) := by
  rw [xpolyHash, polyHash_eq_pow_add_sum, mul_add, Finset.mul_sum]
  congr 1
  · rw [pow_succ, mul_comm]
  · apply Finset.sum_congr rfl
    intro i _
    have hi : (i : ℕ) < m.length := i.2
    have hexp : m.length - (i : ℕ) = (m.length - 1 - (i : ℕ)) + 1 := by omega
    rw [hexp, pow_succ]
    ring

/-- **`H_xpoly` is difference unpredictable.** Over a finite field `F`, `H_xpoly` on messages of
length at most `ℓ` is an `(ℓ + 1) / |F|`-DUF: under a uniformly random key in `F`, the hashes of
two distinct messages of length at most `ℓ` differ by any given `δ` with probability at most
`(ℓ + 1) / |F|`. For `F = GF(2ⁿ)` this is Boneh and Shoup's Remark 7.4. -/
theorem xpolyHash_isDifferenceUnpredictable {F : Type*} [Field F] [Fintype F] (ℓ : ℕ) :
    IsDifferenceUnpredictable
      (fun (k : F) (m : {m : List F // m.length ≤ ℓ}) => xpolyHash k m.1)
      (((ℓ : ℝ) + 1) / Fintype.card F) := by
  classical
  have : Nonempty F := ⟨0⟩
  refine ⟨inferInstance, div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    (Nat.cast_nonneg _), fun m₀ m₁ hne δ => ?_⟩
  obtain ⟨l₀, h₀⟩ := m₀
  obtain ⟨l₁, h₁⟩ := m₁
  have hne' : l₁ ≠ l₀ := fun h => hne (Subtype.ext h.symm)
  -- The difference polynomial, with the predicted difference subtracted.
  set D : Polynomial F := P l₁ - P l₀ - Polynomial.C δ with hDdef
  have hPne : P l₁ ≠ P l₀ := fun h => hne' (P_injective h)
  have hDne : D ≠ 0 := by
    intro hzero
    rw [hDdef] at hzero
    have heq : P l₁ - P l₀ = Polynomial.C δ := sub_eq_zero.mp hzero
    have h0 := congrArg (fun p : Polynomial F => p.eval 0) heq
    simp only [Polynomial.eval_sub, P_eval_zero, Polynomial.eval_C] at h0
    have hδ : δ = 0 := by
      rw [sub_self] at h0
      exact h0.symm
    rw [hδ, Polynomial.C_0, sub_eq_zero] at heq
    exact hPne heq
  have hdeg : D.natDegree ≤ ℓ + 1 := by
    have hd₀ : (P l₀).natDegree ≤ ℓ + 1 := by
      rw [P_degree]
      omega
    have hd₁ : (P l₁).natDegree ≤ ℓ + 1 := by
      rw [P_degree]
      omega
    rw [hDdef]
    calc (P l₁ - P l₀ - Polynomial.C δ).natDegree
        ≤ max (P l₁ - P l₀).natDegree (Polynomial.C δ).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ ℓ + 1 := by
          rw [max_le_iff]
          constructor
          · calc (P l₁ - P l₀).natDegree
                ≤ max (P l₁).natDegree (P l₀).natDegree :=
                  Polynomial.natDegree_sub_le _ _
              _ ≤ ℓ + 1 := max_le hd₁ hd₀
          · rw [Polynomial.natDegree_C]
            omega
  have hcard_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hle : (Finset.univ.filter
      fun k : F => xpolyHash k l₁ - xpolyHash k l₀ = δ).card ≤ ℓ + 1 := by
    have hsubset : (Finset.univ.filter
        fun k : F => xpolyHash k l₁ - xpolyHash k l₀ = δ).val ⊆ D.roots := by
      intro k hk
      simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [Polynomial.mem_roots hDne, Polynomial.IsRoot.def, hDdef,
        Polynomial.eval_sub, Polynomial.eval_sub, P_eval, P_eval, Polynomial.eval_C]
      rw [hk, sub_self]
    calc (Finset.univ.filter fun k : F => xpolyHash k l₁ - xpolyHash k l₀ = δ).card
        ≤ D.natDegree := Polynomial.card_le_degree_of_subset_roots hsubset
      _ ≤ ℓ + 1 := hdeg
  have hcast : (((Finset.univ.filter
      fun k : F => xpolyHash k l₁ - xpolyHash k l₀ = δ).card : ℕ) : ℝ)
      ≤ (ℓ : ℝ) + 1 := by
    have h : (((Finset.univ.filter
        fun k : F => xpolyHash k l₁ - xpolyHash k l₀ = δ).card : ℕ) : ℝ)
        ≤ ((ℓ + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle
    rwa [Nat.cast_add, Nat.cast_one] at h
  unfold differenceProbability
  exact div_le_div_of_nonneg_right hcast (le_of_lt hcard_pos)

/-- **`H_xpoly` modulo a prime** (Boneh and Shoup, Lemma 7.8). For a prime `p` and a length bound
`ℓ`, the hash `H_xpoly` with keys and digests in `ZMod p`, on messages of at most `ℓ` elements of
`ZMod p`, is an `(ℓ + 1) / p`-DUF. -/
theorem xpolyHash_isDifferenceUnpredictable_zmod (p ℓ : ℕ) [Fact p.Prime] :
    IsDifferenceUnpredictable
      (fun (k : ZMod p) (m : {m : List (ZMod p) // m.length ≤ ℓ}) => xpolyHash k m.1)
      (((ℓ : ℝ) + 1) / p) := by
  have h := xpolyHash_isDifferenceUnpredictable (F := ZMod p) ℓ
  rwa [ZMod.card] at h

/-- **The padded `H_xpoly` is pairwise unpredictable** (Boneh and Shoup, equation (7.33)). For a
prime `p` and a length bound `ℓ`, the hash with key `(k₁, k₂)` in `ZMod p × ZMod p` that sends a
message `(a₁, …, a_v)` of length at most `ℓ` to `k₁ ^ (v + 1) + a₁ * k₁ ^ v + ⋯ + a_v * k₁ + k₂`
is an `(ℓ + 1) / p`-PUF. -/
theorem padHash_xpolyHash_isPairwiseUnpredictable_zmod (p ℓ : ℕ) [Fact p.Prime] :
    IsPairwiseUnpredictable
      (padHash fun (k : ZMod p) (m : {m : List (ZMod p) // m.length ≤ ℓ}) => xpolyHash k m.1)
      (((ℓ : ℝ) + 1) / p) := by
  exact (xpolyHash_isDifferenceUnpredictable_zmod p ℓ).isPairwiseUnpredictable_padHash

end Cslib.Crypto.CarterWegman
