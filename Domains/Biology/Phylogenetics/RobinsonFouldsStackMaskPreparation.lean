/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackRepeatWord
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackZeroPadding

/-!
# Prepare the exact padded RF mask table

The physical vertex count produces a square count for indexing and a cubic
count for padding. The unpadded word is not modified. Framing is checked
separately, so this preparation works on every raw word without interpreting
arbitrary numeric payloads as bounds.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- Square the input length using a copy of that input as fuel.
def maskSquareSlots : Fin 5 ↪ Fin 8 := ⟨![0, 7, 2, 5, 6], by decide⟩

-- Use the square word as the repeated unit, and the original count as fuel.
def maskCubeSlots : Fin 5 ↪ Fin 8 := ⟨![2, 0, 3, 5, 6], by decide⟩

-- Consume the cubic count to pad the raw mask table.
def maskPadSlots : Fin 4 ↪ Fin 8 := ⟨![1, 3, 4, 5], by decide⟩

/-- **Prepare a squared physical vertex count and a copy of the padded raw mask table.**
The inputs on 0 and 1 are preserved. The outputs are on 2 and 4.

Source: derived here. -/
noncomputable def prepareMaskTable (k : Fin 8 ↪ K) : Program K Unit :=
  bind (copy (k 0) (k 7) (k 5)) fun _ =>
    bind (repeatWordKeep (maskSquareSlots.trans k)) fun _ =>
      bind (repeatWordKeep (maskCubeSlots.trans k)) fun _ =>
        bind (padNatTable (maskPadSlots.trans k)) fun _ => clear (k 7)

/-- **Actual polynomial runtime for preparing the padded table.** The result preserves
all other stacks and has the exact original raw word plus one default frame per vertex triple.

Source: derived here. -/
theorem prepareMaskTable_run (k : Fin 8 ↪ K) (S : Store K)
    (he : ∀ i : Fin 8, 2 ≤ i.val → S (k i) = []) :
    let n := (S (k 0)).length
    let L := (S (k 1)).length
    let sq := (List.replicate n (S (k 0))).flatten
    let P := S (k 1) ++ List.replicate (n * n * n) false
    Works (prepareMaskTable k)
      (2 * n + 2 + (n * (2 * n + 6) + 4 +
        (n * (2 * (n * n) + 6) + 4 + (3 * (n * n * n) + 2 * L + 4 + (n + 1))))) S
      (some ((), setTwo S (k 2) (k 4) sq P)) := by
  let n := (S (k 0)).length
  let L := (S (k 1)).length
  let sq := (List.replicate n (S (k 0))).flatten
  let cube := (List.replicate n sq).flatten
  let P := S (k 1) ++ List.replicate (n * n * n) false
  let U := update S (k 7) (S (k 0))
  let V := update U (k 2) sq
  let W := update V (k 3) cube
  let T := setTwo W (k 3) (k 4) [] P
  have hs : sq.length = n * n := length_repeatedWord _ _
  have hc : cube.length = n * n * n := by
    simp only [cube, length_repeatedWord, hs, Nat.mul_assoc]
  have hu {i : Fin 8} (hi : i ≠ 7) : U (k i) = S (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hv {i : Fin 8} (hi : i ≠ 2) : V (k i) = U (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hw {i : Fin 8} (hi : i ≠ 3) : W (k i) = V (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hU7 : U (k 7) = S (k 0) := update_self _ _ _
  have hV2 : V (k 2) = sq := update_self _ _ _
  have hW3 : W (k 3) = cube := update_self _ _ _
  have hU0 : U (k 0) = S (k 0) := hu (by decide)
  have hU2 : U (k 2) = [] := (hu (by decide)).trans (he 2 (by decide))
  have hV0 : V (k 0) = S (k 0) := (hv (by decide)).trans hU0
  have hV3 : V (k 3) = [] := (hv (by decide)).trans ((hu (by decide)).trans (he 3 (by decide)))
  have hW1 : W (k 1) = S (k 1) := (hw (by decide)).trans ((hv (by decide)).trans (hu (by decide)))
  have hW4 : W (k 4) = [] := (hw (by decide)).trans ((hv (by decide)).trans
    ((hu (by decide)).trans (he 4 (by decide))))
  have hV5 : V (k 5) = [] := (hv (by decide)).trans ((hu (by decide)).trans (he 5 (by decide)))
  have hV6 : V (k 6) = [] := (hv (by decide)).trans ((hu (by decide)).trans (he 6 (by decide)))
  let c := copy (k 0) (k 7) (k 5)
  let s := repeatWordKeep (maskSquareSlots.trans k)
  let p := repeatWordKeep (maskCubeSlots.trans k)
  let q := padNatTable (maskPadSlots.trans k)
  let l := clear (k 7)
  have hCopy : Works c (2 * n + 2) S (some ((), U)) := by
    have h := copy_run (k 0) (k 7) (k 5) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide)) S (he 5 (by decide))
    simpa only [he 7 (by decide), List.append_nil] using h
  have hSq := repeatWordKeep_run (maskSquareSlots.trans k) U
    ((hu (by decide)).trans (he 5 (by decide))) ((hu (by decide)).trans (he 6 (by decide)))
  change Works s ((U (k 7)).length * (2 * (U (k 0)).length + 6) + 4) U
    (some ((), update U (k 2)
      ((List.replicate (U (k 7)).length (U (k 0))).flatten ++ U (k 2)))) at hSq
  rw [hU7, hU0, hU2, List.append_nil] at hSq
  have hCube := repeatWordKeep_run (maskCubeSlots.trans k) V hV5 hV6
  change Works p ((V (k 0)).length * (2 * (V (k 2)).length + 6) + 4) V
    (some ((), update V (k 3)
      ((List.replicate (V (k 0)).length (V (k 2))).flatten ++ V (k 3)))) at hCube
  rw [hV0, hV2, hV3, List.append_nil, hs] at hCube
  have hPad := padNatTable_run (maskPadSlots.trans k) W ((hw (by decide)).trans hV5)
  change Works q (3 * (W (k 3)).length + 2 * (W (k 1)).length + 4) W
    (some ((), setTwo W (k 3) (k 4) []
      (W (k 1) ++ (List.replicate (W (k 3)).length false ++ W (k 4))))) at hPad
  rw [hW3, hc, hW1, hW4, List.append_nil] at hPad
  have hT7 : T (k 7) = S (k 0) := by
    have h1 : k 7 ≠ k 3 := k.injective.ne (by decide)
    have h2 : k 7 ≠ k 4 := k.injective.ne (by decide)
    have h3 : W (k 7) = S (k 0) := (hw (by decide)).trans ((hv (by decide)).trans hU7)
    simp only [T, setTwo, update_of_ne h1, update_of_ne h2, h3]
  have hEnd : update T (k 7) [] = setTwo S (k 2) (k 4) sq P := by
    funext i
    by_cases h7 : i = k 7
    · subst i
      have h1 : k 7 ≠ k 2 := k.injective.ne (by decide)
      have h2 : k 7 ≠ k 4 := k.injective.ne (by decide)
      simp only [setTwo, update_self, update_of_ne h1, update_of_ne h2, he 7 (by decide)]
    by_cases h4 : i = k 4
    · subst i
      simp only [T, setTwo, update_of_ne h7, update_self]
    by_cases h3 : i = k 3
    · subst i
      have h1 : k 3 ≠ k 2 := k.injective.ne (by decide)
      simp only [T, setTwo, update_of_ne h7, update_of_ne h4, update_of_ne h1, update_self,
        he 3 (by decide)]
    by_cases h2 : i = k 2
    · subst i
      simp only [T, W, V, setTwo, update_of_ne h7, update_of_ne h4, update_of_ne h3, update_self]
    simp only [T, W, V, U, setTwo, update_of_ne h7, update_of_ne h4, update_of_ne h3,
      update_of_ne h2]
  have hClear := clear_run (k 7) T
  rw [hT7, hEnd] at hClear
  exact bind_some (q := fun _ : Unit => bind s fun _ => bind p fun _ => bind q fun _ => l) hCopy
    (bind_some (q := fun _ : Unit => bind p fun _ => bind q fun _ => l) hSq
      (bind_some (q := fun _ : Unit => bind q fun _ => l) hCube
        (bind_some (q := fun _ : Unit => l) hPad hClear)))

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
