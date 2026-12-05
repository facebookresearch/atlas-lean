/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Computability.CommunicationComplexity.GreaterThan

open MathlibExt.Computability.CommunicationComplexity
open GreaterThanSearch

-- The comparison is unsigned, with equality accepted even at width zero.
example : greaterThan 0 0 0 = true := by decide +kernel
example : greaterThan 3 5 5 = true := by decide +kernel
example : greaterThan 3 3 4 = false := by decide +kernel
example : greaterThan 3 4 3 = true := by decide +kernel

example : commComplexity (greaterThan 0) = 0 := commComplexity_greaterThan_zero
example : commComplexity (greaterThan 3) = 4 := commComplexity_greaterThan (by decide)

-- 101 and 100 first differ at the third bit. Complete agreement uses the width sentinel.
example : commonPrefixLength (n := 3) 5 4 = 2 := by decide +kernel
example : commonPrefixLength (n := 3) 5 5 = 3 := by decide +kernel
example : answer 4 (fun _ _ => true) (n := 3) 5 5 = false := by decide +kernel

private def faithfulHash (xs : Fin 2 → Bool) (i : Fin 5) : Bool :=
  if h : i.val < 2 then xs ⟨i.val, h⟩ else false

private def firstCollisionThenFaithful : Fin 6 → Coins 2 := fun j _ =>
  if j = 0 then fun _ _ => false else faithfulHash

-- In binary, 10 and 11 have common length one. A collision at the root sends the search to
-- [2,2]; fresh correct answers make it retreat, descend to [0,1], and then reach [1,1].
example : (runSeq (advance (n := 2) 2 3) 6 (State.initial 2)
    firstCollisionThenFaithful).current.lo = 1 := by decide +kernel

example : (protocol 2 6 (State.initial 2) firstCollisionThenFaithful).eval 2 3 = false := by
  decide +kernel

-- Reusing a colliding hash in every round need not recover: the fresh seed product matters.
example : (protocol 2 6 (State.initial 2) (fun _ _ _ _ => false)).eval 2 3 = true := by
  decide +kernel

example (x y : Fin (2 ^ 3)) :
    (publicProtocol 3 4).errorProb (greaterThan 3) x y ≤ 1 / 16 := by
  calc
    _ ≤ (1 / 2 : ℚ) ^ 4 := error_publicProtocol_le x y
    _ = 1 / 16 := by norm_num

example (x y : Fin (2 ^ 2)) :
    (publicProtocol 2 (precisionFor (1 / 10))).errorProb (greaterThan 2) x y ≤ 1 / 10 :=
  (publicProtocol_spec 2 (by norm_num)).2 x y
