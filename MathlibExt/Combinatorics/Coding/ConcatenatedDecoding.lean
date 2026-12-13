/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Fintype.BigOperators

/-!
# Hard-decision decoding of concatenated codes

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §14.1, Algorithm 14.1.1 and Proposition 14.1.1, pp. 290–291, for a
linear outer $[N,K,D]_{q^k}$ code and a linear inner $[n,k,d]_q$ code; the version for arbitrary
codes over arbitrary alphabets is derived here.
-/

public section

namespace MathlibExt.Combinatorics.Coding.ConcatenatedDecoding

open Finset

variable {M A B I J : Type*}

private noncomputable def nearest {S T K : Type*} [Fintype S] [Nonempty S] [Fintype K]
    [DecidableEq T] (enc : S → K → T) (r : K → T) : S :=
  (univ.exists_min_image (fun a ↦ hammingDist (enc a) r) univ_nonempty).choose

private lemma nearest_le {S T K : Type*} [Fintype S] [Nonempty S] [Fintype K] [DecidableEq T]
    (enc : S → K → T) (r : K → T) (s : S) :
    hammingDist (enc (nearest enc r)) r ≤ hammingDist (enc s) r :=
  (univ.exists_min_image (fun a ↦ hammingDist (enc a) r) univ_nonempty).choose_spec.2 s (mem_univ _)

variable [Fintype M] [Nonempty M] [Fintype A] [Nonempty A] [DecidableEq A]
  [Fintype I] [Fintype J] [DecidableEq B]

/-- **Two-stage minimum-distance decoder.** Decode each received block to an inner symbol
of least Hamming distance, then decode the resulting symbol word to a nearest outer message.
Ties at either step may be resolved arbitrarily.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §14.1, Algorithm 14.1.1 and Figure 14.1, pp. 290–291. The algorithm
applies inner then outer unique decoding to $q$-ary codes. Here both stages choose a nearest
message, allowing arbitrary ties, and the decoder is given for arbitrary finite message and
outer-symbol types and an arbitrary inner alphabet; no running time is claimed. -/
noncomputable def decode (outer : M → I → A) (inner : A → J → B) (r : I × J → B) : M :=
  nearest outer fun i ↦ nearest inner fun j ↦ r (i, j)

/-- **Quarter-product decoding radius.** If distinct inner symbols and outer messages are
separated by at least $d$ and $D$, respectively, hard-decision decoding recovers the message
whenever the received word has strictly fewer than $Dd/4$ errors in total.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §14.1, Proposition 14.1.1, pp. 290–291, for a linear outer
$[N,K,D]_{q^k}$ code and a linear inner $[n,k,d]_q$ code. The statement for arbitrary codes over
arbitrary alphabets, with nearest-codeword decoding at both levels, is derived here. -/
theorem decode_eq_of_four_mul_distance_lt (outer : M → I → A) (inner : A → J → B) {D d : ℕ}
    (ho : ∀ a b, a ≠ b → D ≤ hammingDist (outer a) (outer b))
    (hi : ∀ a b, a ≠ b → d ≤ hammingDist (inner a) (inner b)) (m : M) (r : I × J → B)
    (herr : 4 * hammingDist (fun p ↦ inner (outer m p.1) p.2) r < D * d) :
    decode outer inner r = m := by
  classical
  let y i j := r (i, j)
  let w i := nearest inner (y i)
  let e i := hammingDist (inner (outer m i)) (y i)
  have total : hammingDist (fun p ↦ inner (outer m p.1) p.2) r = ∑ i, e i := by
    simp only [hammingDist, card_filter, Fintype.sum_prod_type, e, y]
  have block (i : I) (h : w i ≠ outer m i) : d ≤ 2 * e i := by
    have h₁ := hi _ _ h
    have h₂ := hammingDist_triangle (inner (w i)) (y i) (inner (outer m i))
    rw [hammingDist_comm (y i)] at h₂
    have h₃ : hammingDist (inner (w i)) (y i) ≤ e i := nearest_le _ _ _
    change d ≤ 2 * hammingDist (inner (outer m i)) (y i)
    dsimp only [e] at h₃
    omega
  have budget : hammingDist w (outer m) * d ≤ 2 * ∑ i, e i := by
    rw [hammingDist, card_filter, sum_mul, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases h : w i ≠ outer m i
    · simpa [h] using block i h
    · simp [h]
  have outerOK : 2 * hammingDist w (outer m) < D := by
    apply Nat.lt_of_mul_lt_mul_right (a := d)
    rw [total] at herr
    rw [mul_assoc]
    omega
  by_contra hn
  have h₁ := ho _ _ hn
  change D ≤ hammingDist (outer (nearest outer w)) (outer m) at h₁
  have h₂ := hammingDist_triangle (outer (nearest outer w)) w (outer m)
  have h₃ := nearest_le outer w m
  rw [hammingDist_comm (outer m)] at h₃
  omega

end MathlibExt.Combinatorics.Coding.ConcatenatedDecoding
