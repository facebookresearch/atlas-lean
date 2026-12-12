/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.TerminalAncestryRootRateInverse
public meta import CSLibExt.Algorithms.Lean.Probability.TerminalAncestryRootRateInverse

open AncestryRoot
#guard hist (fun _ => 1/2) 1 1 == 1/4
#guard hist (fun _ => 1) 2 0 == 1/3
#guard hist (fun _ => 0) 2 0 == 1
