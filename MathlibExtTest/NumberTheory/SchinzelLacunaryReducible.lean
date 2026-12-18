/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SchinzelLacunaryReducible

open Polynomial

-- This residue class uses the order-twelve factor; it is not covered by X+1.
example (k : ℕ) : ¬Irreducible ((5*X^9+6*X^8+3*X^6+8*X^5+9*X^3+6*X^2+8*X+3) *
    X^(12*k+3)+12 : ℤ[X]) := schinzel_lacunary_reducible _
