/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackNatNormalize
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackBinaryOrder

/-!
# Compare raw natural-number payloads on the stack machine

For this canonical codec, `decodeNat` of an arbitrary bit word need not be its
ordinary little-endian value. Normalize with the actual codec before comparing.
The input values never control an iteration count; only the word lengths do.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.TM2Recursive Computability
open StackProgram.Code.Partial FramedCNF

variable {K : Type} [DecidableEq K]

private theorem orderCanonical_run (a b : K) (hab : a ≠ b) (S : Store K) (x y : ℕ)
    (ha : S a = encodeNat x) (hb : S b = encodeNat y) :
    Works (orderBits a b) ((S a).length + (S b).length + 1) S
      (some (compare x y, setTwo S a b [] [])) := by
  have h := orderBits_run a b hab S
  rw [ha, hb, bitsVal_encodeNat, bitsVal_encodeNat] at h
  simpa only [ha, hb] using h

/-- **Order two arbitrary raw natural payloads.** The input words are on stacks zero and one;
canonical words are staged on stacks two and three. All five indicated stacks finish empty.

Source: derived here. -/
noncomputable def orderNatWords (k : Fin 5 ↪ K) : Program K Ordering :=
  bind (normalizeWord (k 0) (k 2) (k 4) (k.injective.ne (by decide))
    (k.injective.ne (by decide)) (k.injective.ne (by decide))) fun _ =>
    bind (normalizeWord (k 1) (k 3) (k 4) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide))) fun _ =>
      orderBits (k 2) (k 3)

/-- **Linear runtime for order on arbitrary raw payloads.** Canonical forms may be one bit
longer, so the bound also covers noncanonical inputs.

Source: derived here. -/
theorem orderNatWords_run (k : Fin 5 ↪ K) (S : Store K)
    (h2 : S (k 2) = []) (h3 : S (k 3) = []) (h4 : S (k 4) = []) :
    Works (orderNatWords k) (3 * ((S (k 0)).length + (S (k 1)).length) + 9) S
      (some (compare (decodeNat (S (k 0))) (decodeNat (S (k 1))),
        setTwo S (k 0) (k 1) [] [])) := by
  let P := normalizeWord (k 0) (k 2) (k 4) (k.injective.ne (by decide))
    (k.injective.ne (by decide)) (k.injective.ne (by decide))
  let Q := normalizeWord (k 1) (k 3) (k 4) (k.injective.ne (by decide))
    (k.injective.ne (by decide)) (k.injective.ne (by decide))
  let R := orderBits (k 2) (k 3)
  let a := normalizeNat (S (k 0))
  let b := normalizeNat (S (k 1))
  let S₁ := setTwo S (k 0) (k 2) [] a
  let S₂ := setTwo S₁ (k 1) (k 3) [] b
  have hS₁ {i : Fin 5} (h0 : i ≠ 0) (h2' : i ≠ 2) : S₁ (k i) = S (k i) := by
    simp only [S₁, setTwo, update_of_ne (k.injective.ne h2'), update_of_ne (k.injective.ne h0)]
  have hS₂ {i : Fin 5} (h1 : i ≠ 1) (h3' : i ≠ 3) : S₂ (k i) = S₁ (k i) := by
    simp only [S₂, setTwo, update_of_ne (k.injective.ne h3'), update_of_ne (k.injective.ne h1)]
  have ha : S₂ (k 2) = a := by
    rw [hS₂ (by decide) (by decide)]
    simp only [S₁, setTwo, update_self]
  have hb : S₂ (k 3) = b := by simp only [S₂, setTwo, update_self]
  have hS₁1 : S₁ (k 1) = S (k 1) := hS₁ (by decide) (by decide)
  have hS₁3 : S₁ (k 3) = [] := (hS₁ (by decide) (by decide)).trans h3
  have hS₁4 : S₁ (k 4) = [] := (hS₁ (by decide) (by decide)).trans h4
  have hP : Works P (2 * (S (k 0)).length + 3) S (some ((), S₁)) := by
    have h := normalizeWord_run (k 0) (k 2) (k 4) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide)) S h4
    simpa only [h2, List.append_nil] using h
  have hQ : Works Q (2 * (S (k 1)).length + 3) S₁ (some ((), S₂)) := by
    have h := normalizeWord_run (k 1) (k 3) (k 4) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide)) S₁ hS₁4
    simpa only [hS₁1, hS₁3, List.append_nil] using h
  have hstate : setTwo S₂ (k 2) (k 3) [] [] = setTwo S (k 0) (k 1) [] [] := by
    funext i
    by_cases h0 : i = k 0 <;> by_cases h1 : i = k 1 <;> by_cases h2' : i = k 2 <;>
      by_cases h3' : i = k 3 <;> simp_all [setTwo, S₂, S₁]
  have hR : Works R (a.length + b.length + 1) S₂
      (some (compare (decodeNat (S (k 0))) (decodeNat (S (k 1))),
        setTwo S (k 0) (k 1) [] [])) := by
    have h := orderCanonical_run (k 2) (k 3) (k.injective.ne (by decide)) S₂
      (decodeNat (S (k 0))) (decodeNat (S (k 1)))
      (ha.trans (normalizeNat_eq_encode_decode _)) (hb.trans (normalizeNat_eq_encode_decode _))
    rw [ha, hb, hstate] at h
    exact h
  have h := bind_some (q := fun _ : Unit => bind Q fun _ => R) hP
    (bind_some (q := fun _ : Unit => R) hQ hR)
  have hA : a.length ≤ (S (k 0)).length + 1 := length_normalizeNat_le _
  have hB : b.length ≤ (S (k 1)).length + 1 := length_normalizeNat_le _
  exact h.mono (by omega)

end Cslib.Complexity.PolynomialEncoding.StackWords
