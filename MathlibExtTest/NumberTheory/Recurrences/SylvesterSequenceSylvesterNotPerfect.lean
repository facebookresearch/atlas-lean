/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.SylvesterSequenceSylvesterNotPerfect

open MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted

namespace MathlibExtTest.NumberTheory.Recurrences.SylvesterSequenceSylvesterNotPerfect

-- `S₂ = 7` is not perfect: its proper divisors sum to `1`.
example : ¬ (7 : ℕ).Perfect := sylvester_not_perfect 2

-- `S₃ = 43` is not perfect.
example : ¬ (43 : ℕ).Perfect := sylvester_not_perfect 3

-- The even term `S₀ = 2` is covered too.
example : ¬ (2 : ℕ).Perfect := sylvester_not_perfect 0

end MathlibExtTest.NumberTheory.Recurrences.SylvesterSequenceSylvesterNotPerfect
