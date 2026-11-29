/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Oracle

/-!
# Transcript evaluation for oracle programs

Computation laws for `OracleComp.evalLog` at the public program constructors `OracleComp.query`
and `OracleComp.done`. These are the named-constructor forms of the raw `FreeM` evaluation laws
in `CSLibExt.Crypto.Framework.Oracle`.
-/

public section

namespace Cslib.Crypto.Framework.OracleComp

variable {X Y α : Type*}

/-- **Transcript law for a query.** For `query x k`, draw the answer `y` from `O x`, run `k y`
against the same oracle `O`, and prepend `(x, y)` to the continuation's transcript, leaving its
output unchanged. -/
theorem evalLog_query (O : X → PMF Y) (x : X) (k : Y → OracleComp X Y α) :
    evalLog O (query x k) =
      (O x).bind fun y => (evalLog O (k y)).map fun p => (p.1, (x, y) :: p.2) := by
  exact evalLog_liftBind O x k

/-- **Transcript law for termination.** Evaluating `done a` against any oracle gives the point
mass at output `a` with an empty transcript. -/
theorem evalLog_done (O : X → PMF Y) (a : α) :
    evalLog O (done a) = PMF.pure (a, []) := by
  exact evalLog_pure O a

end Cslib.Crypto.Framework.OracleComp
