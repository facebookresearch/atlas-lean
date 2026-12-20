/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimitivePrimePowerNormsAtDiscriminantMinus31
meta import MathlibExt.NumberTheory.PrimitivePrimePowerNormsAtDiscriminantMinus31

#print axioms MetaMathlibExt.primitive_norm_exponents_at_discriminant_minus_thirty_one

open MetaMathlibExt.LeidenPrimeNorms

-- The listed primes and the stored factorization types at 47 (split) and 31 (repeated root).
#guard primes 14 == 47 && primes 10 == 31
#guard kind 14 == 0 && kind 10 == 3 && kind 0 == 2 && kind 1 == 1
#guard part (kind 14) == [1, 1, 1] && profile (kind 14) 2 == 4 && profile (kind 10) 0 == 2
-- The stored factors of $X^3+X+1$ modulo 47 are three linear codes.
#guard factors 14 false == [(1, 12, 0, 0, 0), (1, 13, 0, 0, 0), (1, 22, 0, 0, 0)]
#guard list 14 (1, 12, 0, 0, 0) == [12, 1]
-- One of the four primitive pairs of norm $193^3$.
#guard norm 2527 (-512) == 193 ^ 3
#guard (2527, -512) ∈ at193 && at193.card == 4
