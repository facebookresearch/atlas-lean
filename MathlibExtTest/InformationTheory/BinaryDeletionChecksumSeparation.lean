/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryDeletionChecksumSeparation
import Mathlib.Tactic

/-! # Single-deletion separation by a position checksum

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan measures ordinary substitutions on equal-length words. The binary insertion comparisons and modular deletion separation are derived here for a different channel. -/

open MathlibExt.InformationTheory.BinaryDeletionChecksumSeparation
namespace BinaryDeletionChecksumSeparationTest
-- The trace 01 has four distinct length-three parents. Moving the inserted zero across
-- the existing zero changes no word, but all four different words have distinct residues.
example : [moment [false,false,true]%4,moment [false,true,false]%4,
    moment [true,false,true]%4,moment [false,true,true]%4] = [3,2,0,1] := by decide +kernel
end BinaryDeletionChecksumSeparationTest
