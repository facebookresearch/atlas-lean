/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrames
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackNatNormalize
import MathlibExt.Computability.BinaryNatEncoding

/-!
# Bit-length-bounded equality of natural-number payloads

A numeric label in the RF input can have a large value and a noncanonical
representation. Normalize both payloads and compare the resulting words. The
runtime depends on the lengths of the two payloads, never on their values.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.TM2Program Computability
open StackProgram.Code.Partial
open FramedCNF

/-- **Compare natural numbers after normalization.**
Normalize two payloads and test equality using seven distinct stacks.
The input payloads are on stacks `0` and `1`; their canonical forms go to `2` and `3`.
Stacks `4`, `5` and `6` are scratch.

Source: introduced here. -/
noncomputable def compareNatWords {K : Type} [DecidableEq K] (k : Fin 7 ↪ K) : Program K Bool :=
  bind (normalizeWord (k 0) (k 2) (k 4) (k.injective.ne (by decide))
    (k.injective.ne (by decide)) (k.injective.ne (by decide))) fun _ =>
    bind (normalizeWord (k 1) (k 3) (k 4) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide))) fun _ =>
      equalWord (k 2) (k 3) (k 5) (k 6)

private theorem normalize_eq_iff (a b : List Bool) :
    normalizeNat a = normalizeNat b ↔ decodeNat a = decodeNat b := by
  rw [normalizeNat_eq_encode_decode, normalizeNat_eq_encode_decode]
  constructor
  · intro h
    simpa only [decode_encodeNat] using congrArg decodeNat h
  · exact congrArg encodeNat

/-- **Exact comparison of two decoded natural numbers.**
The comparison returns the equality of the two decoded naturals, even for noncanonical
payloads. Both payloads are consumed and their canonical words remain available.

Source: derived here. -/
theorem compareNatWords_run {K : Type} [DecidableEq K] (k : Fin 7 ↪ K) (S : Store K)
    (h2 : S (k 2) = []) (h3 : S (k 3) = []) (h4 : S (k 4) = [])
    (h5 : S (k 5) = []) (h6 : S (k 6) = []) :
    Works (compareNatWords k) (5 * (S (k 0)).length + 2 * (S (k 1)).length + 12) S
      (some (decide (decodeNat (S (k 0)) = decodeNat (S (k 1))),
        setTwo (setTwo S (k 0) (k 2) [] (normalizeNat (S (k 0))))
          (k 1) (k 3) [] (normalizeNat (S (k 1))))) := by
  let P := normalizeWord (k 0) (k 2) (k 4) (k.injective.ne (by decide))
    (k.injective.ne (by decide)) (k.injective.ne (by decide))
  let Q := normalizeWord (k 1) (k 3) (k 4) (k.injective.ne (by decide))
    (k.injective.ne (by decide)) (k.injective.ne (by decide))
  let R := equalWord (k 2) (k 3) (k 5) (k 6)
  let x := normalizeNat (S (k 0))
  let y := normalizeNat (S (k 1))
  let S₁ := setTwo S (k 0) (k 2) [] x
  let S₂ := setTwo S₁ (k 1) (k 3) [] y
  have hS₁ {i : Fin 7} (h0 : i ≠ 0) (h2' : i ≠ 2) : S₁ (k i) = S (k i) := by
    simp only [S₁, setTwo, update_of_ne (k.injective.ne h2'), update_of_ne (k.injective.ne h0)]
  have hS₂ {i : Fin 7} (h1 : i ≠ 1) (h3' : i ≠ 3) : S₂ (k i) = S₁ (k i) := by
    simp only [S₂, setTwo, update_of_ne (k.injective.ne h3'), update_of_ne (k.injective.ne h1)]
  have hA : S₂ (k 2) = x := by
    rw [hS₂ (by decide) (by decide)]
    simp only [S₁, setTwo, update_self]
  have hB : S₂ (k 3) = y := by simp only [S₂, setTwo, update_self]
  have hS₁1 : S₁ (k 1) = S (k 1) := hS₁ (by decide) (by decide)
  have hS₁3 : S₁ (k 3) = [] := (hS₁ (by decide) (by decide)).trans h3
  have hS₁4 : S₁ (k 4) = [] := (hS₁ (by decide) (by decide)).trans h4
  have hS₂5 : S₂ (k 5) = [] := (hS₂ (by decide) (by decide)).trans
    ((hS₁ (by decide) (by decide)).trans h5)
  have hS₂6 : S₂ (k 6) = [] := (hS₂ (by decide) (by decide)).trans
    ((hS₁ (by decide) (by decide)).trans h6)
  have hP : Works P (2 * (S (k 0)).length + 3) S (some ((), S₁)) := by
    have hp := normalizeWord_run (k 0) (k 2) (k 4) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide)) S h4
    simpa only [h2, List.append_nil] using hp
  have hQ : Works Q (2 * (S (k 1)).length + 3) S₁ (some ((), S₂)) := by
    have hq := normalizeWord_run (k 1) (k 3) (k 4) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide)) S₁ hS₁4
    simpa only [hS₁1, hS₁3, List.append_nil] using hq
  have hd : Distinct4 (k 2) (k 3) (k 5) (k 6) :=
    ⟨k.injective.ne (by decide), k.injective.ne (by decide), k.injective.ne (by decide),
      k.injective.ne (by decide), k.injective.ne (by decide), k.injective.ne (by decide)⟩
  have hR : Works R (3 * x.length + 3) S₂
      (some (decide (decodeNat (S (k 0)) = decodeNat (S (k 1))), S₂)) := by
    have hr := equalWord_run (k 2) (k 3) (k 5) (k 6) hd S₂ hS₂5 hS₂6
    rw [hA, hB] at hr
    simpa only [x, y, normalize_eq_iff] using hr
  change Works (bind P fun _ => bind Q fun _ => R) _ S _
  have h := bind_some (q := fun _ : Unit => bind Q (fun _ => R)) hP
    (bind_some (q := fun _ : Unit => R) hQ hR)
  have hx : x.length ≤ (S (k 0)).length + 1 := length_normalizeNat_le _
  exact h.mono (by omega)

end Cslib.Complexity.PolynomialEncoding.StackWords
