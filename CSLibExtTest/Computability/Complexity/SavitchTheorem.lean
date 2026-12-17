/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.SavitchTheorem.NPSPACESubsetPSPACE

/-!
# Tests for the Savitch register program

Small concrete instances: the input read at the boundary cells and inside the input, the run of
the read and of the setup routine on concrete registers, the enumeration of codes, the number of
codes, and Savitch's predicate on codes of width one, both accepting along an edge and rejecting
against its direction.
-/

namespace CSLibExtTest.Computability.Complexity.SavitchTheorem

open Function Relation Cslib.Complexity.Savitch Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

/-! ### Reading the input -/

-- Position `0` and position `|x| + 1` are blank; position `i` holds `x[i - 1]`.
example : rdOut [true, false] 0 = [false, false] := rfl
example : rdOut [true, false] 1 = [true, true] := rfl
example : rdOut [true, false] 2 = [true, false] := rfl
example : rdOut [true, false] 3 = [false, false] := rfl

-- A run of the read on seven registers, the input `[true, false]` reversed in register `0` and
-- the address `2` in two bits in register `1`, writes the code of `false` into register `2`.
example : Exec (fun _ : Unit => (.skip : Cmd (Fin 7) Empty Unit)) (fun _ _ _ => False) 30 0
    (readC 0 1 2 3 4 5 6) (update (update (fun _ => []) 0 [false, true]) 1 (bin 2 2))
    (update (update (update (fun _ => []) 0 [false, true]) 1 (bin 2 2)) 2 [true, false]) := by
  have h := exec_readC (body := fun _ : Unit => (.skip : Cmd (Fin 7) Empty Unit))
    (Ret := fun _ _ _ => False) (B := 30) (n := 0) (x := [true, false]) (w := 2) (pos := 2)
    (s := update (update (fun _ => []) 0 [false, true]) 1 (bin 2 2))
    (inp := 0) (adr := 1) (a := 2) (p := 3) (t1 := 4) (t2 := 5) (y := 6)
    (by decide) rfl rfl (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
    (fun r => by revert r; decide) (by decide)
  exact h

/-! ### The setup -/

-- On the input `[true]` with `e = 1`, `d = 0` and row width `1`, the radius is `2`, the width is
-- `5`, the ruler is `0 0 1 0 0` and the numeral of `2` in two bits is `[false, true]`.
example : setupS 1 0 [true] = 2 := rfl

example : Exec (fun _ : Unit => (.skip : Cmd (Fin 11) Empty Unit)) (fun _ _ _ => False) 100 0
    (setupC 1 0 1 0 1 2 3 4 5 6 7 8 9 10) (update (fun _ => []) 0 [true])
    (update (update (update (update (update (update (fun _ => []) 0 [true]) 1 [true, true])
      2 [true, true]) 3 (List.replicate 5 true)) 4 [false, false, true, false, false])
      5 [false, true]) := by
  have h := exec_setupC (body := fun _ : Unit => (.skip : Cmd (Fin 11) Empty Unit))
    (Ret := fun _ _ _ => False) (B := 100) (n := 0) (L := 60) (x := [true])
    (s := update (fun _ => []) 0 [true]) 1 0 1 (inp := 0) (nn := 1) (sr := 2) (wid := 3)
    (ru := 4) (nr := 5) (one := 6) (cnt := 7) (y1 := 8) (y2 := 9) (cy := 10)
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide)
    (fun r => by revert r; decide) (by decide) (by decide)
  exact h

/-! ### Codes and Savitch's predicate -/

-- There are `2 ^ 3` codes of width three.
example : Fintype.card (FixedCode 3) = 8 := card_fixedCode 3

-- The enumeration of the bitstrings of length two finds `[true, false]`.
example : anyPrefix (fun l => l == [true, false]) 2 [] = true := rfl

-- The one edge `[false] → [true]` among the codes of width one.
private def E1 (u v : List Bool) : Bool := u == [false] && v == [true]

example : reachCode 1 E1 1 [false] [true] = true :=
  (reachCode_iff_reflTransGen (W := 1) (E := E1) (u := [false]) (v := [true]) rfl rfl).mpr
    (.single ⟨rfl, rfl, rfl⟩)

example : reachCode 1 E1 1 [true] [false] = false := by
  have key : ∀ y, ReflTransGen (codeEdge 1 E1) [true] y → y = [true] := by
    intro y hy
    induction hy with
    | refl => rfl
    | tail _ hbc ih =>
      have h := hbc.2.2
      rw [ih] at h
      simp [E1] at h
  cases h : reachCode 1 E1 1 [true] [false]
  · rfl
  · exact absurd (key _ ((reachCode_iff_reflTransGen (W := 1) (E := E1) (u := [true])
      (v := [false]) rfl rfl).mp h)) (by decide)

end CSLibExtTest.Computability.Complexity.SavitchTheorem
