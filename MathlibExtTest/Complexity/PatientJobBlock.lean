/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PatientJobBlock
import Mathlib.Tactic

-- Enumerate service words, run the actual clock and sum the earned ticket weights.
-- A jobs take two ticks, B jobs one; patience probabilities are 1/2 and 3/4.
private def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun w => [true::w,false::w]
private def pay (A B : ℕ) (s : List Bool) := (s.foldl (fun v job =>
  if job then (v.1+2,v.2+A*2^v.1*4^(11-v.1)) else (v.1+1,v.2+B*3^v.1*4^(11-v.1))) (0,0)).2
private def uniqueBest (A B : ℕ) (s : List Bool) := ((words 7).filter fun w => w.count true==4).all fun t =>
  (s==t) || decide (pay A B t<pay A B s)

example : uniqueBest 4329 1024 [true,true,false,false,false,true,true]=true ∧
  uniqueBest 481 256 [true,false,false,false,true,true,true]=true := by decide
