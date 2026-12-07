/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.BinaryBTSP
public import Domains.Biology.BinaryBTSP

@[expose] public section

namespace WantedExt.Biology.BinaryBTSPWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.Neuroscience.BinaryBTSP
open scoped unitInterval

/-- The memory trace is the neurons whose input count strictly exceeds the threshold. -/
noncomputable def memoryTrace {m n : ℕ} (weights : Fin n → Fin m → Bool)
    (x : Fin m → Bool) (v_th : ℝ) : Set (Fin n) :=
  {j | v_th < (inputCount x (weights j) : ℝ)}

end WantedExt.Biology.BinaryBTSPWanted
