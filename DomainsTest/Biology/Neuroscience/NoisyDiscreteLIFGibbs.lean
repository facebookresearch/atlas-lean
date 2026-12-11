/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.NoisyDiscreteLIFGibbs
import Mathlib.Tactic.NormNum

open Neuroscience.NoisyDiscreteLIF

-- Equality at threshold takes the reset branch, including the self-synaptic input.
example : oneNeuronStep 1 (1 / 2) (1 / 2) (1 / 2) 1 1 (-2) = -1 := by
  norm_num [oneNeuronStep]

-- On a silent step the self-synaptic input vanishes and the leak retains voltage.
example : oneNeuronStep 1 (1 / 2) (1 / 2) (1 / 2) 1 (-1) (1 / 4) = 1 / 4 := by
  norm_num [oneNeuronStep]
