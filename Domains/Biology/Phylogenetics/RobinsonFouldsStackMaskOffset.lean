/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackRepeatWord
public import Domains.Biology.Phylogenetics.RobinsonFouldsMaskIndexMath

/-!
# Form the original audit mask index on TM2

Append the two products of physical lengths and the last unary coordinate.
The first five inputs are preserved. The calculation does not decode a
numeric value into a loop bound, and the output length is exactly the stock
`auditMaskIndex` when the three coordinates are valid vertices.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Place the first coordinate and the squared physical size.**

Source: derived here. -/
def maskOuterRepeatStacks (k : Fin 8 ↪ K) : Fin 5 ↪ K :=
  (⟨![4, 0, 5, 6, 7], by decide⟩ : Fin 5 ↪ Fin 8).trans k

/-- **Place the middle coordinate and the physical size.**

Source: derived here. -/
def maskMiddleRepeatStacks (k : Fin 8 ↪ K) : Fin 5 ↪ K :=
  (⟨![3, 1, 5, 6, 7], by decide⟩ : Fin 5 ↪ Fin 8).trans k

/-- **Write the flattened physical offset of a mask query.** Stacks 0–2 hold the three unary
coordinates, 3 and 4 hold lengths `n` and `n²`; stack 5 receives the offset.

Source: derived here. -/
noncomputable def stackMaskOffset (k : Fin 8 ↪ K) : Program K Unit :=
  bind (repeatWordKeep (maskOuterRepeatStacks k)) fun _ =>
    bind (repeatWordKeep (maskMiddleRepeatStacks k)) fun _ => copy (k 2) (k 5) (k 6)

/-- **Exact physical index and actual TM2 runtime.** All input words are preserved. The result
is a word of the original mask index length, not an alternative encoding of a mask.

Source: derived here. -/
theorem stackMaskOffset_run (k : Fin 8 ↪ K) (S : Store K) {n : ℕ} (u v w : Fin n)
    (h0 : (S (k 0)).length = u.val) (h1 : (S (k 1)).length = v.val)
    (h2 : (S (k 2)).length = w.val) (h3 : (S (k 3)).length = n) (h4 : (S (k 4)).length = n * n)
    (h5 : S (k 5) = []) (h6 : S (k 6) = []) (h7 : S (k 7) = []) :
    ∃ word : List Bool, word.length = (auditMaskIndex n ((u, v), w)).val ∧
      Works (stackMaskOffset k)
        (u.val * (2 * (n * n) + 6) + 4 + (v.val * (2 * n + 6) + 4 + (2 * w.val + 2))) S
        (some ((), update S (k 5) word)) := by
  let outer := (List.replicate u.val (S (k 4))).flatten
  let middle := (List.replicate v.val (S (k 3))).flatten
  let word := S (k 2) ++ (middle ++ outer)
  let A := update S (k 5) outer
  let B := update S (k 5) (middle ++ outer)
  refine ⟨word, ?_, ?_⟩
  · rw [auditMaskIndex_value]
    simp only [word, outer, middle, List.length_append, length_repeatedWord, h2, h3, h4]
    ring
  have hA {i : Fin 8} (hi : i ≠ 5) : A (k i) = S (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hB {i : Fin 8} (hi : i ≠ 5) : B (k i) = S (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hA5 : A (k 5) = outer := update_self _ _ _
  have hB5 : B (k 5) = middle ++ outer := update_self _ _ _
  let P := repeatWordKeep (maskOuterRepeatStacks k)
  let Q := repeatWordKeep (maskMiddleRepeatStacks k)
  let R := copy (k 2) (k 5) (k 6)
  have hp := repeatWordKeep_run (maskOuterRepeatStacks k) S h6 h7
  change Works P ((S (k 0)).length * (2 * (S (k 4)).length + 6) + 4) S
    (some ((), update S (k 5)
      ((List.replicate (S (k 0)).length (S (k 4))).flatten ++ S (k 5)))) at hp
  have hp' : Works P (u.val * (2 * (n * n) + 6) + 4) S (some ((), A)) := by
    simpa only [h0, h4, h5, List.append_nil] using hp
  have hq := repeatWordKeep_run (maskMiddleRepeatStacks k) A
    ((hA (by decide)).trans h6) ((hA (by decide)).trans h7)
  change Works Q ((A (k 1)).length * (2 * (A (k 3)).length + 6) + 4) A
    (some ((), update A (k 5)
      ((List.replicate (A (k 1)).length (A (k 3))).flatten ++ A (k 5)))) at hq
  have hq' : Works Q (v.val * (2 * n + 6) + 4) A (some ((), B)) := by
    have ha1 : A (k 1) = S (k 1) := hA (by decide)
    have ha3 : A (k 3) = S (k 3) := hA (by decide)
    simpa only [ha1, ha3, h1, h3, hA5, A, B, update_idem] using hq
  have hr := copy_run (k 2) (k 5) (k 6) (k.injective.ne (by decide))
    (k.injective.ne (by decide)) (k.injective.ne (by decide)) B ((hB (by decide)).trans h6)
  have hr' : Works R (2 * w.val + 2) B (some ((), update S (k 5) word)) := by
    have hb2 : B (k 2) = S (k 2) := hB (by decide)
    simpa only [hb2, hB5, h2, B, update_idem] using hr
  exact bind_some (q := fun _ : Unit => bind Q fun _ => R) hp'
    (bind_some (q := fun _ : Unit => R) hq' hr')

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
