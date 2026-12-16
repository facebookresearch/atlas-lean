/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Distance of the Chinese remainder code

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.17, pp. 107–108. For increasing primes and $1\le
k<n$ the exercise asks for a product bound and a Hamming separation bound. Here both are
proved, also allowing $k=n$ and the vacuous distinct-message case $k=0$.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.ChineseRemainderCode

open Finset
variable {n k : ℕ}

/-- **Message bound.** For the ordered moduli $p_0,\ldots,p_{n-1}$, the message alphabet has
size $K=\prod_{i<k}p_i$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.17, pp. 107–108, for $1\le k<n$ and increasing prime
moduli. -/
def messageBound (p : Fin n → ℕ) (hk : k ≤ n) : ℕ := ∏ i : Fin k, p (i.castLE hk)

/-- **Residue encoder.** Coordinate $i$ of the encoding of $m$ is $m\bmod p_i$, in its own
alphabet $\{0,\ldots,p_i-1\}$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.17, pp. 107–108, for messages below the product of
the first $k$ primes. -/
def encode (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime) {K : ℕ} (m : Fin K) (i : Fin n) : Fin (p i) :=
  ⟨m.val % p i, Nat.mod_lt _ (hp i).pos⟩

private lemma index_le (e : Fin k ↪o Fin n) (i : Fin k) : i.val ≤ (e i).val := by
  obtain ⟨j, hj⟩ := i
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have h := e.strictMono (show (⟨j, by omega⟩ : Fin k) < ⟨j+1, hj⟩ by exact Nat.lt_succ_self j)
    exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt h)

private lemma prefix_le_prod {p : Fin n → ℕ} (hm : Monotone p) (hp : ∀ i, 0 < p i)
    (hk : k ≤ n) {s : Finset (Fin n)} (hs : k ≤ s.card) : messageBound p hk ≤ ∏ i ∈ s, p i := by
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq hs
  let e := t.orderEmbOfFin ht
  calc messageBound p hk ≤ ∏ i : Fin k, p (e i) :=
         prod_le_prod fun i _ ↦ hm (show i.castLE hk ≤ e i from index_le e i)
       _ = ∏ i ∈ t, p i := by
         change (∏ i, p (e.toEmbedding i)) = _
         rw [← prod_map univ e.toEmbedding p]; simp only [e, map_orderEmbOfFin_univ]
       _ ≤ ∏ i ∈ s, p i := Nat.le_of_dvd (prod_pos fun i _ ↦ hp i)
         (prod_dvd_prod_of_subset _ _ _ hts)

private lemma modEq_prod {p : Fin n → ℕ} (hm : StrictMono p) (hp : ∀ i, (p i).Prime)
    (s : Finset (Fin n)) {a b : ℕ} (h : ∀ i ∈ s, a ≡ b [MOD p i]) : a ≡ b [MOD ∏ i ∈ s, p i] := by
  induction s using Finset.induction_on with
  | empty => simpa using Nat.modEq_one (a := a) (b := b)
  | @insert i s hi ih =>
    rw [prod_insert hi]
    apply (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.prod_right fun j hj ↦
      (Nat.coprime_primes (hp i) (hp j)).mpr (hm.injective.ne fun he ↦ hi (he ▸ hj)))).mp
    exact ⟨h i (mem_insert_self ..), ih fun j hj ↦ h j (mem_insert_of_mem hj)⟩

/-- **Product and Hamming separation.** Let the moduli $p_0<\cdots<p_{n-1}$ be strictly
increasing primes, $k\le n$ and $K=\prod_{i<k}p_i$. For distinct messages below $K$, the
product of the moduli at differing coordinates, multiplied by $K$, exceeds $N=\prod_i p_i$. The
Hamming distance between the two residue words is at least $n-k+1$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.17, pp. 107–108, for $1\le k<n$. This formulation
also allows $k=n$, and is vacuous for $k=0$. -/
theorem distance_bounds (p : Fin n → ℕ) (hm : StrictMono p) (hp : ∀ i, (p i).Prime) (hk : k ≤ n)
    {a b : Fin (messageBound p hk)} (hab : a ≠ b) :
    (∏ i, p i) < messageBound p hk *
      ∏ i ∈ univ.filter (fun i ↦ encode p hp a i ≠ encode p hp b i), p i ∧
    n - k + 1 ≤ hammingDist (encode p hp a) (encode p hp b) := by
  let E := fun i ↦ encode p hp a i = encode p hp b i
  let s := univ.filter E
  have he : (a : ℕ) ≡ b [MOD ∏ i ∈ s, p i] :=
    modEq_prod hm hp _ fun _ hi ↦ congrArg Fin.val (mem_filter.mp hi).2
  have hsmall : ∏ i ∈ s, p i < messageBound p hk := by
    by_contra! h
    exact hab (Fin.ext (he.eq_of_lt_of_lt (a.isLt.trans_le h) (b.isLt.trans_le h)))
  constructor
  · rw [← prod_filter_mul_prod_filter_not univ E p]
    exact Nat.mul_lt_mul_of_pos_right hsmall (prod_pos fun i _ ↦ (hp i).pos)
  · have hcard : s.card < k := lt_of_not_ge fun h ↦
      hsmall.not_ge (prefix_le_prod hm.monotone (fun i ↦ (hp i).pos) hk h)
    have hsum : s.card + hammingDist (encode p hp a) (encode p hp b) = n := by
      simpa only [s, E, hammingDist, card_univ, Fintype.card_fin] using
        univ.card_filter_add_card_filter_not E
    omega

end MathlibExt.Combinatorics.Coding.ChineseRemainderCode
