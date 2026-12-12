/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.PumpingLemma
public import MathlibExt.Data.Nat.BitEncodingLaws
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Binary representations of primes

Pumping a nonempty block of a large prime's shortest binary word can produce a larger multiple
of that prime. Appending the block acts on residues by an injective affine map, so a positive
number of extra copies returns the prefix to its original residue before the suffix is read.
-/

@[expose] public section

namespace Cslib.Language

/-- **Binary words of prime value.** A word belongs if its big-endian numerical value is prime.
Any number of leading $0$ bits is allowed.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, December 28, 2018, Lecture 3,
Exercise 3(y), p. 23 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks about binary representations; allowing leading zeros is our convention. -/
def binaryPrimeWords : Language Bool := {w | (Nat.ofBitsBE w).Prime}

/-- **Canonical binary words of prime value.** A word must have prime big-endian value $p$ and
length equal to the bit length of $p$, so it is written without leading zeros.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, December 28, 2018, Lecture 3,
Exercise 3(y), p. 23 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise does not specify a leading-zero convention; here the spelling is shortest. -/
def canonicalBinaryPrimeWords : Language Bool :=
  {w | w ∈ binaryPrimeWords ∧ w.length = (Nat.ofBitsBE w).size}

-- Extra copies of a block act on the prefix value by iterating a single affine map.
private theorem append_copies_mod (p : ℕ) (a v : List Bool) (k : ℕ) :
    (Nat.ofBitsBE (a ++ (List.replicate k v).flatten) : ZMod p) =
      (fun t : ZMod p ↦ t * 2 ^ v.length + Nat.ofBitsBE v)^[k] (Nat.ofBitsBE a) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ← List.append_assoc, ih,
      Function.iterate_succ_apply, Nat.ofBitsBE_append]
    push_cast
    rfl

private theorem exists_extra_copies {p : ℕ} (hp : p.Prime) (hodd : 2 < p) (a v : List Bool) :
    ∃ k > 0, (Nat.ofBitsBE (a ++ (List.replicate k v).flatten) : ZMod p) = Nat.ofBitsBE a := by
  let _ : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    exact fun h ↦ Nat.not_dvd_of_pos_of_lt (by decide) hodd ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  let f := fun t : ZMod p ↦ t * 2 ^ v.length + Nat.ofBitsBE v
  have hf : Function.Injective f := fun _ _ h ↦
    mul_right_cancel₀ (pow_ne_zero _ htwo) (add_right_cancel h)
  obtain ⟨k, hk, hfix⟩ := hf.mem_periodicPts (Nat.ofBitsBE a)
  exact ⟨k, hk, (append_copies_mod p a v k).trans hfix⟩

-- A proper suffix cannot account for all the bits of a shortest spelling. Thus the prefix
-- through the first copy is already positive, including when the pump starts at the first bit.
private theorem prefix_pos {a z : List Bool} {p : ℕ} (ha : 0 < a.length)
    (hval : Nat.ofBitsBE (a ++ z) = p) (hlen : (a ++ z).length = p.size) :
    0 < Nat.ofBitsBE a := by
  have hz : z.length < p.size := by rw [← hlen, List.length_append]; omega
  by_contra! h
  rw [Nat.ofBitsBE_append, Nat.eq_zero_of_le_zero h, Nat.zero_mul, Nat.zero_add] at hval
  exact (Nat.not_lt_of_ge (Nat.lt_size.mp hz)) (hval ▸ Nat.ofBitsBE_lt z)

private theorem not_isRegular_between_binaryPrimes {L : Language Bool}
    (hcanon : canonicalBinaryPrimeWords ≤ L) (hprime : L ≤ binaryPrimeWords) : ¬L.IsRegular := by
  apply not_isRegular_of_pumping
  intro n
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (2 ^ n + 3)
  let w := Nat.toBitsBE p.size p
  have hw : Nat.ofBitsBE w = p := Nat.ofBitsBE_toBitsBE_size p
  have hlen : w.length = p.size := Nat.length_toBitsBE _ _
  have hmem : w ∈ canonicalBinaryPrimeWords := by
    change (Nat.ofBitsBE w).Prime ∧ w.length = (Nat.ofBitsBE w).size
    exact hw ▸ ⟨hp, hlen⟩
  refine ⟨w, hcanon hmem, ?_, ?_⟩
  · rw [hlen]
    exact (Nat.lt_size.mpr (by omega)).le
  intro x v z heq _ hv
  let a := x ++ v
  have hval : Nat.ofBitsBE (a ++ z) = p := heq ▸ hw
  have hvlen := List.length_pos_iff.mpr hv
  have ha : 0 < Nat.ofBitsBE a := prefix_pos (by simp [a]; omega) hval (heq ▸ hlen)
  have hodd : 2 < p := (Nat.le_add_left 3 (2 ^ n)).trans hlarge
  obtain ⟨k, hk, hres⟩ := exists_extra_copies hp hodd a v
  let extra := (List.replicate k v).flatten
  have hextra : 0 < extra.length := by
    cases k with
    | zero => omega
    | succ k => simp [extra, List.replicate_succ]; omega
  have hgrow : Nat.ofBitsBE a < Nat.ofBitsBE (a ++ extra) := by
    rw [Nat.ofBitsBE_append a extra]
    exact (lt_mul_of_one_lt_right ha (Nat.one_lt_two_pow hextra.ne')).trans_le (Nat.le_add_right ..)
  refine ⟨k + 1, fun hmem ↦ ?_⟩
  rw [pump_succ] at hmem
  have hq : (Nat.ofBitsBE ((a ++ extra) ++ z)).Prime := hprime hmem
  have hdvd : p ∣ Nat.ofBitsBE ((a ++ extra) ++ z) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.ofBitsBE_append, Nat.cast_add, Nat.cast_mul, hres, ← Nat.cast_mul, ← Nat.cast_add,
      ← Nat.ofBitsBE_append, hval, ZMod.natCast_self]
  have hlt : p < Nat.ofBitsBE ((a ++ extra) ++ z) := by
    rw [← hval, Nat.ofBitsBE_append a z, Nat.ofBitsBE_append (a ++ extra) z]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hgrow (by positivity)) _
  exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd)

/-- **Binary prime values are not regular.** No finite automaton recognizes precisely the
big-endian binary words with prime value when leading $0$ bits are allowed.

Source: posed as an exercise in Jeff Erickson, *Models of Computation*, Spring 2018, December 28,
2018, Lecture 3,
Exercise 3(y), p. 23 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise does not prescribe the treatment of leading zeros. -/
theorem not_isRegular_binaryPrimeWords : ¬binaryPrimeWords.IsRegular :=
  not_isRegular_between_binaryPrimes (fun _ hw ↦ hw.1) le_rfl

/-- **Canonical binary prime values are not regular.** No finite automaton recognizes precisely
the shortest big-endian binary spellings of the primes, with no leading $0$ bits.

Source: posed as an exercise in Jeff Erickson, *Models of Computation*, Spring 2018, December 28,
2018, Lecture 3,
Exercise 3(y), p. 23 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise does not prescribe the treatment of leading zeros. -/
theorem not_isRegular_canonicalBinaryPrimeWords : ¬canonicalBinaryPrimeWords.IsRegular :=
  not_isRegular_between_binaryPrimes le_rfl (fun _ hw ↦ hw.1)

end Cslib.Language
