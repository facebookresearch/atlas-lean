/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.List.WordTiling
meta import MathlibExt.Data.List.WordTiling

/-! Two interior boundaries on three letters yield four cuts, even for repeated letters. -/

namespace List.WordTiling.TestsWordTiling

private def check : IO Unit := do
  unless (tilings [0,0,1]).length == 4 && tilings ([] : List ℕ) == [[]] do
    throw (IO.userError "cut enumeration")
#eval check

end List.WordTiling.TestsWordTiling
