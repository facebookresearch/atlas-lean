/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LateStockSwapCalibration
import Mathlib.Tactic

-- Replay each prefix ticket word on stock of one, two, or three units. Then
-- settle two certain terminal purchases at prices two and one in both orders.
private def prefixes : ℕ → ℕ → List (ℕ × ℕ)
  | 0,_ => [(0,1)]
  | n+1,p => (prefixes n p).flatMap fun (j,w) => [(j+1,p*w),(j,(3-p)*w)]
private def sell (s : ℕ) (prices : List ℕ) := (prices.take s).sum
private def delta (f : List ℕ) (p n : ℕ) := ((prefixes n p).map fun (j,w) => w*
  ((List.range 3).map fun i => f[i]!*(sell (i+1-j) [2,1]-sell (i+1-j) [1,2])).sum).sum

example : (List.range 3).all (fun j => delta [2,4,2] 1 j==delta [2,3,3] 2 j)=true ∧
    delta [2,3,3] 2 3<delta [2,4,2] 1 3 ∧ delta [2,3,3] 2 5<delta [2,4,2] 1 5 := by decide
