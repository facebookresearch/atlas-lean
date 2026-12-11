/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.LogReg.TermCompile
public meta import CSLibExt.Computability.Complexity.LogReg.TermCompile

import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Tests for the compiler from terms to log-space register programs: the shape of compiled
programs, and runs of compiled comparisons, branches and loops proved with `Tm.compile_spec`. -/

namespace Cslib.Complexity.LogReg.Tests

open Tm

#guard need (add (const 3) len : Tm 0) = 2
#guard need (iter 2 len (fun _ => const 0) (fun _ => v 0) (v 1) : Tm 0) = 6
#guard (var 0 : Tm 1).compile (R := 3) (fun _ => 1) 0 2 = .prim (.copy 0 1)
#guard (const 2 : Tm 0).compile (R := 2) Fin.elim0 0 1 =
  .seq (.seq (.prim (.zero 0)) (.seq (.prim (.dbl 0)) (.prim (.inc 0)))) (.prim (.dbl 0))
#guard (half len : Tm 0).compile (R := 2) Fin.elim0 0 1 = .seq (.prim (.len 0)) (.prim (.half 0))

/-- A comparison of the two variables. -/
def ltT : Tm 2 := ltb (v 0) (v 1)

/-- A branch on the first variable. -/
def iteT : Tm 2 := ite (v 0) (v 1) (const 0)

/-- A loop running `|x|` rounds that sets its accumulator to the variable. -/
def iterT : Tm 1 := iter 1 len (fun _ => const 0) (fun _ => v 0) (v 1)

#guard need ltT = 2
#guard ltT.compile (R := 5) ![0, 1] 2 3 =
  .seq (.prim (.copy 3 0)) (.seq (.prim (.copy 4 1))
    (.ite (.lt 3 4) (.seq (.prim (.zero 2)) (.prim (.inc 2))) (.prim (.zero 2))))
#guard need iteT = 2
#guard iteT.compile (R := 5) ![0, 1] 2 3 =
  .seq (.prim (.copy 3 0)) (.seq (.prim (.zero 4))
    (.ite (.eq 3 4) (.prim (.zero 2)) (.prim (.copy 2 1))))
#guard need iterT = 4
#guard iterT.compile (R := 6) ![0] 1 2 =
  .seq (.prim (.len 2)) (.seq (.prim (.zero 3)) (.seq (.seq .skip (.prim (.zero 4)))
    (.seq (.loop (.lt 3 2) (.seq (.seq (.seq .skip (.prim (.copy 5 0)))
      (.seq .skip (.prim (.copy 4 5)))) (.prim (.dec 2)))) (.prim (.copy 1 4)))))

/-- The compiled comparison of `1` and `2` writes `1`. -/
example (x : List Bool) :
    WP x 3 (ltT.compile (R := 5) ![0, 1] 2 3) ![1, 2, 0, 0, 0] fun σ => σ (reg 2) = 1 :=
  (compile_spec ltT ![0, 1] 2 3 ![1, 2] _ (by decide) (by decide) (by decide) (by decide)
    (fun i => by fin_cases i <;> decide) (by decide) (by simp [ltT])).mono
    fun _ h => h.1

/-- The compiled branch on `0` takes the `else` branch and writes `0`. -/
example (x : List Bool) :
    WP x 6 (iteT.compile (R := 5) ![0, 1] 2 3) ![0, 5, 4, 0, 0] fun σ => σ (reg 2) = 0 :=
  (compile_spec iteT ![0, 1] 2 3 ![0, 5] _ (by decide) (by decide) (by decide) (by decide)
    (fun i => by fin_cases i <;> decide) (by decide) (by simp [iteT])).mono
    fun _ h => h.1

/-- The compiled loop on an input of length `2` sets the output to the variable, `7`. -/
example :
    WP [true, false] 8 (iterT.compile (R := 6) ![0] 1 2) ![7, 0, 0, 0, 0, 0]
      fun σ => σ (reg 1) = 7 :=
  (compile_spec iterT ![0] 1 2 ![7] _ (by decide) (by decide) (by decide) (by decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (by simp [iterT, orbit_succ, orbit_zero])).mono
    fun _ h => h.1

end Cslib.Complexity.LogReg.Tests

#print axioms Cslib.Complexity.LogReg.constProg_spec
#print axioms Cslib.Complexity.LogReg.Tm.compile_spec
#print axioms Cslib.Complexity.LogReg.Tm.exists_program
