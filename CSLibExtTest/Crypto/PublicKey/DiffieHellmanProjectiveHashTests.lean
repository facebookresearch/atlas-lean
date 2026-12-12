/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Crypto.PublicKey.DiffieHellmanProjectiveHash

/-! # Examples of projective hashing in the cyclic group of order five -/

open Cslib.Crypto.PublicKey Cslib.Crypto.PublicKey.DiffieHellmanProjectiveHash

private abbrev elt (a : ZMod 5) : Multiplicative (ZMod 5) := Multiplicative.ofAdd a

-- The projection and the direct evaluation on a Diffie–Hellman pair.
example : projection (elt 1) (elt 2) (2 : ZMod 5) 1 = elt 4 := by decide

example : eval (elt 3) (elt 1) (2 : ZMod 5) 1 = gpow (elt 4) (3 : ZMod 5) := by decide

-- A nonzero tag uses both projected keys; the zero tag selects the first key.
example : taggedProjection (elt 1) (elt 2) (2 : ZMod 5) 1 1 3 = (elt 4, elt 2) := by decide

example : taggedEval (elt 3) (elt 1) (2 : ZMod 5) 1 1 3 2 =
    gpow (elt 4 * gpow (elt 2) (2 : ZMod 5)) (3 : ZMod 5) := by decide

example : taggedEval (elt 3) (elt 1) (2 : ZMod 5) 1 1 3 0 = elt 2 := by decide
