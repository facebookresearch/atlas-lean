/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.WeakMemory.X86TSOSequentialConsistency

set_option autoImplicit false

namespace Cslib.Semantics.WeakMemory.X86TSO.SC

/-- Every finite sequentially consistent execution reaching an accepted final program state
is an execution of the same program on the x86-TSO abstract machine, obtained by flushing each
store immediately after its execution. The initial and final program state, shared memory and
lock owner are preserved, all TSO buffers are empty at both endpoints, and the visible trace
including read results is unchanged. Acceptance is the program's predicate `done`.

Source: P. Sewell, S. Sarkar, S. Owens, F. Zappa Nardelli and M. O. Myreen,
[x86-TSO: A Rigorous and Usable Programmer's Model for x86 Multiprocessors](https://www.cl.cam.ac.uk/~pes20/weakmemory/cacm.pdf),
Communications of the ACM 53(7):89–97, 2010, §§3.1 and 5. -/
public theorem_wanted outcome_of_sc_immediate
    {T A V Q : Type*} [DecidableEq T] [DecidableEq A]
    (program : LTS Q (Option (Label T A V))) (done : Q → Prop)
    (c d : Q × Storage T A V) (es : List (Option (Label T A V)))
    (run : (coupled program storageMachine).MTr c es d) (accepted : done d.1) :
    (coupled program (abstractMachine T A V)).MTr (boundary c)
        (es.flatMap immediate) (boundary d) ∧
      Outcome program (abstractMachine T A V) done (boundary c) (visibleTrace es) (boundary d)

end Cslib.Semantics.WeakMemory.X86TSO.SC
