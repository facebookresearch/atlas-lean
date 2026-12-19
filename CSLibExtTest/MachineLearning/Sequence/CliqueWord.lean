/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Sequence.CliqueWord

open Cslib.MachineLearning.Sequence.CliqueWord

-- In an edgeless graph, no vertex is compatible with two simultaneous one bits.
example : compatible (⊥ : SimpleGraph (Fin 2)) (fun _ => true) = ∅ := by decide

-- In a complete two-vertex graph, both components can emit that same word.
example : compatible (⊤ : SimpleGraph (Fin 2)) (fun _ => true) = Finset.univ := by decide
