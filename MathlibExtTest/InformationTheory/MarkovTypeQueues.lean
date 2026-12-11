/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.MarkovTypeQueues

open InformationTheory

-- Rotating which excursion from false comes first preserves all transition counts,
-- but the successor queues must still distinguish the two words.
example := (markov_type_queues (X := Bool)).1.ne
  (show (false, [false, true]) ≠ (false, [true, false]) by decide)
