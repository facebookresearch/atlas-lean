/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.CharP.Pi
import Mathlib.Algebra.CharP.Two

/-!
# The family of binary Hamming codes

Index positions by their nonzero binary labels, rather than by the corresponding positive integers.

## Reference

* V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
  August 26, 2025, §2.4, Definition 2.4.1, Proposition 2.4.2 and the paragraph following its proof.
-/

@[expose] public section

namespace Cslib.CodingTheory.BinaryHamming

open Finset Matrix LinearCode

/-- **Hamming code positions.** With $r\ge1$ check bits, the positions are labeled by the
nonzero binary vectors of length $r$ (the binary expansions of $1,\ldots,2^r-1$).

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, Definition 2.4.1. -/
abbrev Position (r : ℕ+) := {v : Fin r → ZMod 2 // v ≠ 0}

/-- **Hamming parity-check matrix.** For $r\ge1$, the column at each nonzero $r$-bit label
is the label itself.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, Definition 2.4.1. -/
def checkMatrix (r : ℕ+) : Matrix (Fin r) (Position r) (ZMod 2) := fun i j ↦ j.val i

/-- **Binary Hamming code.** For $r\ge1$, take all binary words annihilated by the parity-check
matrix whose columns are the distinct nonzero binary vectors of length $r$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, Definition 2.4.1. -/
def code (r : ℕ+) : LinearCode (ZMod 2) (Position r) := ofParityCheck (checkMatrix r)

variable {r : ℕ+}

private theorem syndrome_single (j : Position r) :
    syndrome (checkMatrix r) (Pi.single j 1) = j.val :=
  mulVec_single_one _ _

private theorem synd_support (x : Position r → ZMod 2) :
    syndrome (checkMatrix r) x = ∑ j ∈ univ.filter (fun j ↦ x j ≠ 0), j.val := by
  ext i
  rw [Finset.sum_apply, Finset.sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases h : x j = 0
  · simp [h]
  · have h1 : x j = 1 := by
      have bits : ∀ v : ZMod 2, v ≠ 0 → v = 1 := by decide
      exact bits _ h
    simp [h1, checkMatrix]

private theorem length_eq (r : ℕ+) : Fintype.card (Position r) = 2 ^ (r : ℕ) - 1 := by
  simp [Position, Fintype.card_subtype_compl]

private theorem rank_checkMatrix (r : ℕ+) : (checkMatrix r).rank = r := by
  have hs : Function.Surjective (checkMatrix r).mulVecLin := by
    intro v
    by_cases h : v = 0
    · exact ⟨0, (map_zero _).trans h.symm⟩
    · exact ⟨Pi.single (⟨v, h⟩ : Position r) 1, syndrome_single _⟩
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_fin_fun]

/-- **Length and dimension of binary Hamming codes.** The binary Hamming code with $r\ge1$
check bits has length $2^r-1$ and dimension $2^r-r-1$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, Definition 2.4.1, which states the parameters
$[2^r-1,2^r-r-1]_2$. -/
theorem length_dimension (r : ℕ+) : Fintype.card (Position r) = 2 ^ (r : ℕ) - 1 ∧
    Module.finrank (ZMod 2) (code r) = 2 ^ (r : ℕ) - r - 1 := by
  refine ⟨length_eq r, ?_⟩
  rw [code, finrank_ofParityCheck, length_eq, rank_checkMatrix]
  omega

private theorem three_le_minDist (r : ℕ+) : 3 ≤ (code r).minDist := by
  rw [minDist_eq_minWeight, le_minWeight_iff]
  intro x hx hne
  have hs := mem_ofParityCheck.mp hx
  rw [synd_support] at hs
  let S := univ.filter fun j ↦ x j ≠ 0
  change ∑ j ∈ S, j.val = 0 at hs
  suffices 3 ≤ S.card by exact_mod_cast this
  have hpos : 0 < S.card := hammingNorm_pos_iff.mpr hne
  by_contra! hlt
  rcases (by omega : S.card = 1 ∨ S.card = 2) with h | h
  · obtain ⟨j, hj⟩ := card_eq_one.mp h
    simp [hj, j.property] at hs
  · obtain ⟨j, k, hjk, hj⟩ := card_eq_two.mp h
    have hsum : j.val + k.val = 0 := by simpa [hj, hjk] using hs
    exact hjk (Subtype.ext (CharTwo.add_eq_zero.mp hsum))

/-- **Distance of binary Hamming codes.** The binary Hamming code with $r\ge2$ check bits has
minimum Hamming distance exactly $3$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, §2.4, Proposition 2.4.2. -/
theorem minDist_eq_three (r : ℕ+) (hr : 2 ≤ (r : ℕ)) : (code r).minDist = 3 := by
  apply le_antisymm _ (three_le_minDist r)
  have hfour : 2 ^ 2 ≤ 2 ^ (r : ℕ) := Nat.pow_le_pow_right (by decide) hr
  have hcard : 1 < Fintype.card (Position r) := by rw [length_eq]; omega
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hcard
  let c : Position r := ⟨a.val + b.val, fun h ↦ hab (Subtype.ext (CharTwo.add_eq_zero.mp h))⟩
  have hac : a ≠ c := by
    intro h
    apply b.property
    exact add_left_cancel (a := a.val) (by simpa [c] using congrArg Subtype.val h.symm)
  have hbc : b ≠ c := by
    intro h
    apply a.property
    exact add_right_cancel (b := b.val) (by simpa [c] using congrArg Subtype.val h.symm)
  let S : Finset (Position r) := {a, b, c}
  let x (j : Position r) : ZMod 2 := if j ∈ S then 1 else 0
  have hsupp : univ.filter (fun j ↦ x j ≠ 0) = S := by ext; simp [x]
  have hwt : hammingNorm x = 3 := by
    change (univ.filter _).card = 3
    rw [hsupp]; simp [S, hab, hac, hbc]
  have hx : x ∈ code r := by
    rw [code, mem_ofParityCheck, synd_support, hsupp]
    have heq : ∑ j ∈ S, j.val = a.val + (b.val + c.val) := by simp [S, hab, hac, hbc]
    rw [heq, ← add_assoc]
    exact CharTwo.add_self_eq_zero _
  rw [minDist_eq_minWeight]
  simpa [hwt] using minWeight_le hx (hammingNorm_pos_iff.mp (by omega))

/-- **Perfectness of the binary Hamming code.** For $r\ge2$, write $N=2^r-1$. The code meets
the radius-one Hamming bound with equality: $|C|(1+N)=2^N$. Every binary word of length $N$
is within Hamming distance one of exactly one codeword.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, §2.4, the paragraph after Proposition 2.4.2, and Definition
1.7.3. -/
theorem perfect (r : ℕ+) (hr : 2 ≤ (r : ℕ)) :
    let N := Fintype.card (Position r)
    Nat.card (code r) * (1 + N) = 2 ^ N ∧
      ∀ y : Position r → ZMod 2, ∃! c : code r, hammingDist y c.val ≤ 1 := by
  dsimp only
  constructor
  · have hlt : (r : ℕ) < 2 ^ (r : ℕ) := Nat.lt_two_pow_self
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, (length_dimension r).2,
      length_eq, show 1 + (2 ^ (r : ℕ) - 1) = 2 ^ (r : ℕ) by omega, ← pow_add]
    congr 1
    omega
  intro y
  let H := checkMatrix r
  let s := syndrome H y
  have exists_close : ∃ c : code r, hammingDist y c.val ≤ 1 := by
    by_cases hs : s = 0
    · exact ⟨⟨y, mem_ofParityCheck.mpr hs⟩, by simp⟩
    · let j : Position r := ⟨s, hs⟩
      let e : Position r → ZMod 2 := Pi.single j 1
      have he : syndrome H e = s := syndrome_single j
      have hx : y - e ∈ code r := mem_ofParityCheck.mpr (by rw [syndrome_sub, he]; exact sub_self s)
      refine ⟨⟨y - e, hx⟩, ?_⟩
      rw [hammingDist_eq_hammingNorm_sub]
      change hammingNorm (y - (y - e)) ≤ 1
      rw [sub_sub_cancel]
      change (univ.filter _).card ≤ 1
      apply (card_le_card (t := {j}) ?_).trans (by simp)
      intro i hi
      by_contra hi'
      have hij : i ≠ j := by simpa using hi'
      exact (mem_filter.mp hi).2 (Pi.single_eq_of_ne hij _)
  obtain ⟨c, hc⟩ := exists_close
  refine ⟨c, hc, fun b hb ↦ ?_⟩
  by_contra hne
  have h := minDist_le b.property c.property (fun he ↦ hne (Subtype.ext he))
  rw [minDist_eq_three r hr] at h
  have h3 : 3 ≤ hammingDist b.val c.val := by exact_mod_cast h
  have := hammingDist_triangle_left b.val c.val y
  omega

end Cslib.CodingTheory.BinaryHamming
