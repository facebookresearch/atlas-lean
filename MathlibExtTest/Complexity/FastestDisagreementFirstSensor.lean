/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FastestDisagreementFirstSensor
import Mathlib.Tactic

-- Try every two-sensor continuation after each possible first sign, using actual
-- ticket probabilities for the six sensors, independently of any sorted-rank formula.
private def ways (p : List ℕ) (r : ℕ) := ((p.erase r).flatMap fun a =>
  (((p.erase r).erase a).map fun b => r*a*b)).foldl min 1000
private def best (p : List ℕ) (r : ℕ) := ways p r+ways (p.map (10-·)) (10-r)
private def rates : List ℕ := [1,2,4,6,8,9]

example : rates.map (best rates)=[26,24,20,20,24,26] := by decide
