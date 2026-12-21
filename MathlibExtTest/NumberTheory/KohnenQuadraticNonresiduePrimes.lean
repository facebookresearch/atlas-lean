/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KohnenQuadraticNonresiduePrimes

open MetaMathlibExt

-- The residue statement still applies to a nonsquarefree radicand.
example : {p : ℕ | p.Prime ∧ p % 4 = 3 ∧ ¬ IsSquare (27 : ZMod p)}.Infinite :=
  kohnen_infinite_nonresidue_primes (d := 27) (by decide)
