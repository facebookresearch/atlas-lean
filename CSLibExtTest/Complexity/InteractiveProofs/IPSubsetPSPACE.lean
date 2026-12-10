/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.InteractiveProofs.IPSubsetPSPACE.Interp
public import CSLibExt.Complexity.InteractiveProofs.IPSubsetPSPACE.Program
public import CSLibExt.Complexity.InteractiveProofs.IPSubsetPSPACE

/-! Tests for `IP ⊆ PSPACE` and the register programs behind it: a one-command program deciding
the full language through `mem_PSPACE_of_exec`, small evaluations of the enumerations and the
fixed-width numerals, and the main theorem. -/

namespace CSLibExtTest.Complexity.InteractiveProofs.IPSubsetPSPACE

open Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

/-- Two registers: the input and the result. -/
inductive TR
  | I | Rs
  deriving DecidableEq

instance instFintypeTR : Fintype TR := Fintype.ofList [.I, .Rs] (by intro x; cases x <;> simp)

/-- The program that pushes `true` on its result register decides the full language in
polynomial space. -/
example : {x : List Bool | (fun _ => true) x = true} ∈
    Cslib.Turing.MultiTapeTM.Classes.PSPACE :=
  mem_PSPACE_of_exec (R := TR) (J := Empty) (P := Empty)
    ⟨Empty.elim, .push .Rs true, .I, .Rs⟩
    ⟨Empty.elim, fun j => j.elim, fun j => j.elim, fun j => j.elim, fun j => j.elim, Empty.elim⟩
    (Polynomial.X + 1) (fun _ => true)
    (fun x => ⟨_, Exec.push ⟨Nat.zero_le _, fun r => by cases r <;> simp⟩, by simp⟩)

/-- The coin strings of length two, in the order of the enumeration. -/
example : enumC 2 [] = [[false, false], [true, false], [false, true], [true, true]] := rfl

/-- The strings of length at most one, in the order of the enumeration. -/
example : enumLE 1 [] = [[], [false], [true]] := rfl

/-- Fixed-width numerals are least significant bit first. -/
example : bin 4 6 = [false, true, true, false] := rfl

/-- Ripple-carry addition on numerals. -/
example : addAux false (bin 4 6) (bin 4 5) = bin 4 11 := addAux_bin 4 6 5 false

/-- The main theorem: every decision problem with an interactive proof is in PSPACE. -/
example : Cslib.Complexity.Classes.IP ⊆ Cslib.Complexity.Classes.PSPACE :=
  Cslib.Complexity.InteractiveProofs.ip_subset_pspace

/-- The value in consistency form on no rounds counts the accepting consistent coin strings. -/
example (cap S : ℕ) (Vmsg : List Bool × List Bool × List (List Bool) → List Bool)
    (Vdec : List Bool × List Bool × List (List Bool) → Bool) (x : List Bool) :
    optC cap S Vmsg Vdec x [] 0 = ((enumC S []).filter fun w => Vdec (x, w, [])).length := by
  simp [optC, consP, tr]

/-- The numeral $2^{s+1}$ of width $s + 2$. -/
example : bin 4 (2 ^ 3) = [false, false, false, true] := bin_pow 3

end CSLibExtTest.Complexity.InteractiveProofs.IPSubsetPSPACE
