/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
import MathlibExt.InformationTheory.HammingBall
import Mathlib.Data.BitVec

/-!
# The perfect binary Golay code

Reference: D. J. C. MacKay, [*Information Theory, Inference, and Learning Algorithms*](https://www.inference.org.uk/itprnn/book.pdf),
§13.3, p. 209, item 3 and (13.5).
-/

public section

namespace GolayBits

/-- Carryless multiplication by `1 + X + X^5 + X^6 + X^7 + X^9 + X^11`, bit zero first.
Degree at most `11 + 11 = 22` means no coefficient is truncated at width 23. -/
private def encodeBits (m : BitVec 12) : BitVec 23 :=
  let v := m.setWidth 23
  v ^^^ (v <<< 1) ^^^ (v <<< 5) ^^^ (v <<< 6) ^^^ (v <<< 7) ^^^ (v <<< 9) ^^^ (v <<< 11)

/-- Encoding preserves addition over the binary field. -/
private theorem encodeBits_xor (a b : BitVec 12) :
    encodeBits (a ^^^ b) = encodeBits a ^^^ encodeBits b := by
  simp only [encodeBits, BitVec.setWidth_xor, BitVec.shiftLeft_xor_distrib]
  ac_rfl

/-- The generator itself attains weight seven. -/
private theorem weight_one : (encodeBits 1).cpop.toNat = 7 := by decide +kernel

-- A kernel-reduced finite certificate over messages (not over pairs of codewords).
private def passes (k : ℕ) : Bool :=
  decide (k = 0 ∨ 7 ≤ (encodeBits (BitVec.ofNat 12 k)).cpop.toNat)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
-- Kernel reduction checks all 4096 messages and their 23-bit weights.
private theorem all_pass : (List.range 4096).all passes = true := by decide +kernel

private theorem seven_le_weight (m : BitVec 12) (hm : m ≠ 0) : 7 ≤ (encodeBits m).cpop.toNat := by
  have h := List.all_eq_true.mp all_pass m.toNat (List.mem_range.mpr m.isLt)
  have hh : m.toNat = 0 ∨ 7 ≤ (encodeBits m).cpop.toNat := by
    simpa [passes, BitVec.ofNat_toNat] using h
  exact hh.resolve_left fun hz ↦ hm (BitVec.toNat_eq.mpr hz)

end GolayBits

namespace Cslib.CodingTheory.Golay

/-- Every radius-three ball among binary words of length 23 has `1 + 23 + 253 + 1771` words. -/
private theorem card_ball_three (c : Fin 23 → ZMod 2) : (Hamming.ball c 3).card = 2048 := by
  rw [Hamming.card_ball, Fintype.card_fin, ZMod.card]
  decide

/-- No linearity or concrete construction is needed: the cardinality and separation of the
binary Golay code already imply unique decoding of every received word within radius three. -/
private theorem existsUnique_codeword_of_card_dist (C : Set (Fin 23 → ZMod 2))
    (hcard : Nat.card C = 2 ^ 12)
    (hsep : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 7 ≤ hammingDist a b) (y : Fin 23 → ZMod 2) :
    ∃! c : C, hammingDist y c.val ≤ 3 := by
  classical
  let B (c : C) := Hamming.ball c.val 3
  have unique {a b : C} {z : Fin 23 → ZMod 2} (ha : z ∈ B a) (hb : z ∈ B b) : a = b := by
    by_contra hab
    have := hsep a a.property b b.property (fun h ↦ hab (Subtype.ext h))
    have := hammingDist_triangle_right a.val b.val z
    have := Hamming.mem_ball.mp ha
    have := Hamming.mem_ball.mp hb
    omega
  have disj : (↑(Finset.univ : Finset C) : Set C).PairwiseDisjoint B := by
    intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun _ ha hb ↦ hab (unique ha hb)
  rw [Nat.card_eq_fintype_card] at hcard
  have cover : Finset.univ.biUnion B = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion disj]
    simp only [B, card_ball_three, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hcard, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    decide
  obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp (cover ▸ Finset.mem_univ y : y ∈ Finset.univ.biUnion B)
  refine ⟨c, (hammingDist_comm y c.val).trans_le (Hamming.mem_ball.mp hc), fun b hb ↦ ?_⟩
  apply unique (a := b) (b := c) (z := y) _ hc
  change y ∈ Hamming.ball b.val 3
  rw [Hamming.mem_ball, hammingDist_comm]
  exact hb

end Cslib.CodingTheory.Golay

namespace Cslib.CodingTheory.Golay

open GolayBits LinearCode

/-- Coordinates of a binary word, least significant bit first. -/
private def wordOfBits {n : ℕ} (a : BitVec n) (i : Fin n) : ZMod 2 := if a.getLsbD i then 1 else 0

private theorem wordOfBits_injective (n : ℕ) : Function.Injective (@wordOfBits n) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e := congrFun h ⟨i, hi⟩
  change (if a.getLsbD i then (1 : ZMod 2) else 0) = (if b.getLsbD i then 1 else 0) at e
  have inj : ∀ p q : Bool,
      (if p then (1 : ZMod 2) else 0) = (if q then 1 else 0) → p = q := by decide
  exact inj _ _ e

@[simp] private theorem wordOfBits_zero (n : ℕ) : wordOfBits (0 : BitVec n) = 0 := by
  funext i
  simp [wordOfBits]

/-- Bitwise XOR is pointwise addition over the binary field. -/
private theorem wordOfBits_xor {n : ℕ} (a b : BitVec n) :
    wordOfBits (a ^^^ b) = wordOfBits a + wordOfBits b := by
  funext i
  simp only [wordOfBits, Pi.add_apply, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> decide

private theorem cpop_eq_sum {n : ℕ} (a : BitVec n) (k : ℕ) :
    a.cpopNatRec k 0 = ∑ j ∈ Finset.range k, (a.getLsbD j).toNat := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq, ih]; simp

/-- Hamming distance counts precisely the set bits of the XOR. -/
private theorem hammingDist_wordOfBits {n : ℕ} (a b : BitVec n) :
    hammingDist (wordOfBits a) (wordOfBits b) = (a ^^^ b).cpop.toNat := by
  rw [BitVec.toNat_cpop, cpop_eq_sum, ← Fin.sum_univ_eq_sum_range, hammingDist, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [wordOfBits, BitVec.getLsbD_xor]
  have bitDist : ∀ p q : Bool, (if (if p then (1 : ZMod 2) else 0) ≠ (if q then 1 else 0)
      then 1 else 0) = (p ^^ q).toNat := by decide
  exact bitDist _ _

private theorem encode_injective : Function.Injective encodeBits := by
  intro a b h
  by_contra hne
  have hw := seven_le_weight (a ^^^ b) (fun hz ↦ hne (BitVec.xor_eq_zero_iff.mp hz))
  simp [encodeBits_xor, h] at hw

/-- **Binary Golay code.** This length-$23$ binary linear code consists of the coefficient words
of $m(X)(1+X+X^5+X^6+X^7+X^9+X^{11})$, where $m$ ranges over binary polynomials of degree
less than $12$.

Source: D. J. C. MacKay,
[*Information Theory, Inference, and Learning Algorithms*](https://www.inference.org.uk/itprnn/book.pdf),
Cambridge University Press 2003, online Version 7.2 of March 28, 2005, §13.3, p. 209, item
3, which describes the binary Golay code by its parameters; this generator polynomial is not
taken from the source. -/
def binaryGolay : LinearCode (ZMod 2) (Fin 23) where
  carrier := Set.range fun m ↦ wordOfBits (encodeBits m)
  zero_mem' := ⟨0, wordOfBits_zero 23⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a ^^^ b, by simp only [encodeBits_xor, wordOfBits_xor]⟩
  smul_mem' := by
    rintro r _ ⟨m, rfl⟩
    have bits : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
    rcases bits r with rfl | rfl
    · exact ⟨0, (wordOfBits_zero 23).trans (zero_smul _ _).symm⟩
    · exact ⟨m, (one_smul _ _).symm⟩

/-- Distinct messages give exactly `2^12` codewords. -/
private theorem card_binaryGolay : Nat.card binaryGolay = 2 ^ 12 := by
  change Nat.card (Set.range (wordOfBits ∘ encodeBits)) = _
  rw [Nat.card_range_of_injective ((wordOfBits_injective 23).comp encode_injective),
    Nat.card_congr (@BitVec.equivFin 12).toEquiv, Nat.card_fin]

/-- Dimension of the binary Golay code. -/
private theorem finrank_binaryGolay : Module.finrank (ZMod 2) binaryGolay = 12 := by
  apply Nat.pow_right_injective (a := 2) (by decide)
  simpa [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] using card_binaryGolay

private theorem weight_encode (m : BitVec 12) :
    hammingNorm (wordOfBits (encodeBits m)) = (encodeBits m).cpop.toNat := by
  rw [← hammingDist_zero_right, ← wordOfBits_zero 23, hammingDist_wordOfBits]
  change (encodeBits m ^^^ 0#23).cpop.toNat = _
  rw [BitVec.xor_zero]

/-- The nonzero weight bound is sharp on the generator word. -/
private theorem minDist_binaryGolay : binaryGolay.minDist = 7 := by
  rw [minDist_eq_minWeight]
  apply le_antisymm
  · have hw := (weight_encode 1).trans weight_one
    have hm : wordOfBits (encodeBits 1) ∈ binaryGolay := ⟨1, rfl⟩
    calc binaryGolay.minWeight ≤ (hammingNorm (wordOfBits (encodeBits 1)) : ℕ∞) :=
           minWeight_le hm (hammingNorm_pos_iff.mp (by omega))
         _ = 7 := by rw [hw]; norm_num
  · rw [le_minWeight_iff]
    rintro _ ⟨m, rfl⟩ hne
    have hm : m ≠ 0 := fun h ↦ hne (h ▸ wordOfBits_zero 23)
    rw [weight_encode]
    exact_mod_cast seven_le_weight m hm

/-- **Perfect binary Golay code.** The length-$23$ binary Golay code has $2^{12}$ codewords.
For every received binary word there is exactly one codeword at Hamming distance at most
three.

Source: D. J. C. MacKay,
[*Information Theory, Inference, and Learning Algorithms*](https://www.inference.org.uk/itprnn/book.pdf),
Cambridge University Press 2003, online Version 7.2 of March 28, 2005, §13.3, p. 209, item 3
and (13.5). -/
theorem binaryGolay_perfect : Nat.card binaryGolay = 2 ^ 12 ∧
    ∀ y : Fin 23 → ZMod 2, ∃! c : binaryGolay, hammingDist y c.val ≤ 3 := by
  refine ⟨card_binaryGolay, existsUnique_codeword_of_card_dist _ card_binaryGolay ?_⟩
  intro a ha b hb hab
  have h := minDist_le (C := binaryGolay) ha hb hab
  rw [minDist_binaryGolay] at h
  exact_mod_cast h

/-- **Parameters of the binary Golay code.** Its dimension over the binary field is $12$ and
its minimum Hamming distance is $7$.

Source: D. J. C. MacKay,
[*Information Theory, Inference, and Learning Algorithms*](https://www.inference.org.uk/itprnn/book.pdf),
Cambridge University Press 2003, online Version 7.2 of March 28, 2005, §13.3, p. 209, item
3, for the code; the parameters are proved here. -/
theorem binaryGolay_parameters :
    Module.finrank (ZMod 2) binaryGolay = 12 ∧ binaryGolay.minDist = 7 :=
  ⟨finrank_binaryGolay, minDist_binaryGolay⟩

end Cslib.CodingTheory.Golay
