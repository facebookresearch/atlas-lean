/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Program.Compile
public meta import CSLibExt.Computability.Complexity.USTCON.Program.Compile

/-! Tests for the compiler from terms to log-space register programs. -/

namespace Cslib.Complexity.USTCON.Program.Tests

open Cslib.Complexity.LogReg Tm

#guard need (add (const 3) len : Tm 0) = 2
#guard need (iter 2 len (fun _ => const 0) (fun _ => v 0) (v 1) : Tm 0) = 6
#guard (var 0 : Tm 1).compile (R := 3) (fun _ => 1) 0 2 = .prim (.copy 0 1)
#guard (const 2 : Tm 0).compile (R := 2) Fin.elim0 0 1 =
  .seq (.seq (.prim (.zero 0)) (.seq (.prim (.dbl 0)) (.prim (.inc 0)))) (.prim (.dbl 0))
#guard (half len : Tm 0).compile (R := 2) Fin.elim0 0 1 = .seq (.prim (.len 0)) (.prim (.half 0))

end Cslib.Complexity.USTCON.Program.Tests

#print axioms Cslib.Complexity.USTCON.Program.constProg_spec
#print axioms Cslib.Complexity.USTCON.Program.Tm.compile_spec
#print axioms Cslib.Complexity.USTCON.Program.Tm.exists_program
