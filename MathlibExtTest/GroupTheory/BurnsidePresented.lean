/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.BurnsidePresented

namespace BurnsidePresentedTest

open MathlibExt.GroupTheory.BurnsideHigmanEmbeddingKourovka12Problem32Wanted

/-- The group is the presented group on `S` and all `n`-th powers. -/
example (n m : ℕ) (S : Finset (FreeGroup (Fin m))) :
    BurnsidePresented n m S =
      PresentedGroup ((S : Set (FreeGroup (Fin m))) ∪
        Set.range fun w : FreeGroup (Fin m) => w ^ n) :=
  rfl

end BurnsidePresentedTest
