/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FInformationMarkovProcessing

open InformationTheory Real

-- Deterministic rows and an impossible intermediate letter are permitted.
example (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ici 0) f) (h1 : f 1 = 0) :=
  f_information_markov_processing (fun _ : Bool => (1:ℝ)/2)
    (fun (_ x : Bool) => if x then (0:ℝ) else 1) (fun x y : Bool => if y = x then 1 else 0)
    (by norm_num) (by norm_num) (by intros; split <;> norm_num) (by simp)
    (by intros; split <;> norm_num) (by simp) f hf h1
