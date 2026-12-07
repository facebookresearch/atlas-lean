/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.BellantoniCook

open Cslib.BellantoniCookWanted

-- Compose the one-bit successor with itself, using only a safe argument.
example : (fun _ y ↦ 2 * (2 * y 0 + 1) + 1 : BCFun 0 1) ∈ bellantoniCook.carrier 0 1 := by
  obtain ⟨_, _, hsucc, _, _, hcomp, _⟩ := bellantoniCook.closed
  exact hcomp (p := 0) (q := 1) (h := bcSucc 1)
    (gs := fun j ↦ Fin.elim0 j) (ts := fun _ ↦ bcSucc 1)
    (hsucc 1) (fun j ↦ Fin.elim0 j) (fun _ ↦ hsucc 1)

-- Reconstruct a normal input by recursion on its binary notation. In each step the
-- successor reads only the safe argument, which is the recursive result.
example : (fun x _ ↦ x 0 : BCFun 1 0) ∈ bellantoniCook.carrier 1 0 := by
  obtain ⟨hzero, hproj, hsucc, _, _, hcomp, hrec⟩ := bellantoniCook.closed
  let lastSafe := bcProj 1 1 (Fin.natAdd 1 (0 : Fin 1))
  let step (i : Fin 2) : BCFun 1 1 := fun x y ↦
    bcSucc i (fun j ↦ Fin.elim0 j) (fun _ ↦ lastSafe x y)
  have hstep (i : Fin 2) : step i ∈ bellantoniCook.carrier 1 1 :=
    hcomp (p := 1) (q := 1) (h := bcSucc i)
      (gs := fun j ↦ Fin.elim0 j) (ts := fun _ ↦ lastSafe)
      (hsucc i) (fun j ↦ Fin.elim0 j) (fun _ ↦ hproj 1 1 (Fin.natAdd 1 (0 : Fin 1)))
  refine hrec (p := 0) (q := 0) (g := bcZero) (h := step) (f := fun x _ ↦ x 0)
    hzero hstep ?_ ?_
  · intro x y hx
    exact hx
  · intro x y z i hbit _
    first | exact hbit | simpa [step, lastSafe, bcSucc, bcProj] using hbit
