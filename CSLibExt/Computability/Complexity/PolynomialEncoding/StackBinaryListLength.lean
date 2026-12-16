/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackBinaryCount
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFieldScan
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds

/-!
# Obtain the canonical number of vertices from a raw label list

Read the outer framing of the list and count its fields in unary, then
convert that physical count to canonical binary. The numeric label values
are not used for a loop bound. Malformed framing causes failure.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function Computability MetaMathlibExt.BitstringEncoding
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Compute the canonical length of a raw natural-number list.** Stack 0 is the input, 1–2
are scratch, and 3 receives the length.

Source: derived here. -/
noncomputable def binaryNatListLength (k : Fin 4 ↪ K) : Program K Unit :=
  bind (countNatList (k 0) (k 1) (k 2) (k.injective.ne (by decide))
    (k.injective.ne (by decide)) (k.injective.ne (by decide))) fun _ =>
    countIntoBinary (k 2) (k 3) (k 1)

/-- **The framed length computation has an actual quadratic time bound.** The bound depends
only on bits of input, including malformed framing and noncanonical natural payloads.

Source: derived here. -/
theorem binaryNatListLength_run (k : Fin 4 ↪ K) (S : Store K)
    (h₁ : S (k 1) = []) (h₂ : S (k 2) = []) (h₃ : S (k 3) = []) :
    Works (binaryNatListLength k) (4 * (S (k 0)).length + 2 +
      ((S (k 0)).length + 1) * (2 * (S (k 0)).length + 4)) S
      ((bitDecode (α := List ℕ) (S (k 0))).map fun as =>
        ((), setTwo S (k 0) (k 3) [] (encodeNat as.length))) := by
  let a := k 0
  let t := k 1
  let c := k 2
  let b := k 3
  let P := countNatList a t c (k.injective.ne (by decide)) (k.injective.ne (by decide))
    (k.injective.ne (by decide))
  let Q := countIntoBinary c b t
  have hP := countNatList_run a t c (k.injective.ne (by decide)) (k.injective.ne (by decide))
    (k.injective.ne (by decide)) S h₁ h₂
  change Works (bind P (fun _ => Q)) (4 * (S a).length + 2 +
    ((S a).length + 1) * (2 * (S a).length + 4)) S _
  cases hd : bitDecode (α := List ℕ) (S a) with
  | none =>
    have h : Works P (4 * (S a).length + 2) S none := by
      simpa only [hd, Option.map_none] using hP
    exact (bind_none (q := fun _ : Unit => Q) h).mono (Nat.le_add_right _ _)
  | some as =>
    let U := setTwo S a c [] (List.replicate as.length true)
    have h : Works P (4 * (S a).length + 2) S (some ((), U)) := by
      simpa only [hd, Option.map_some] using hP
    have hU {i : Fin 4} (ha : i ≠ 0) (hc : i ≠ 2) : U (k i) = S (k i) := by
      simp only [U, setTwo, a, c, update_of_ne (k.injective.ne ha),
        update_of_ne (k.injective.ne hc)]
    have hu₁ : U t = [] := (hU (by decide) (by decide)).trans h₁
    have hu₃ : U b = [] := (hU (by decide) (by decide)).trans h₃
    have hu₂ : U c = List.replicate as.length true := by simp only [U, setTwo, update_self]
    have hQ := countIntoBinary_run c b t (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) U 0 hu₃ hu₁
    have hstore : setTwo U c b [] (encodeNat as.length) =
        setTwo S a b [] (encodeNat as.length) := by
      funext i
      by_cases hc : i = c
      · subst i
        have hcb : c ≠ b := k.injective.ne (by decide)
        have hca : c ≠ a := k.injective.ne (by decide)
        simp [setTwo, hcb, hca, show S c = [] from h₂]
      by_cases hb : i = b <;> simp [U, setTwo, hc, hb]
    have hQ' : Works Q ((as.length + 1) * (2 * as.length + 4)) U
        (some ((), setTwo S a b [] (encodeNat as.length))) := by
      simpa only [hu₂, hu₃, List.length_replicate, List.length_nil, Nat.add_zero, Nat.zero_add,
        hstore] using hQ
    have hLen : as.length ≤ (S a).length := decoded_list_length_le hd
    have hquad : (as.length + 1) * (2 * as.length + 4) ≤
        ((S a).length + 1) * (2 * (S a).length + 4) :=
      Nat.mul_le_mul (Nat.add_le_add_right hLen 1) (by omega)
    exact (bind_some (q := fun _ : Unit => Q) h hQ').mono (Nat.add_le_add_left hquad _)

end Cslib.Complexity.PolynomialEncoding.StackWords
