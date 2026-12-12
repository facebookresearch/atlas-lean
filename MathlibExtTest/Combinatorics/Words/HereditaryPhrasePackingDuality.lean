/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.HereditaryPhrasePackingDuality
public meta import MathlibExt.Combinatorics.Words.HereditaryPhrasePackingDuality

open PhrasePack
example : Run (fun i j => j≤i+2) 0 3 [0,2] :=
  .cons (by decide) (by decide) (.cons (by decide) (by decide) .nil)
