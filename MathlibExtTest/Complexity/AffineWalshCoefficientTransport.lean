/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AffineWalshCoefficientTransport
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (c : Finset (Fin n) → ℝ) (m : Fin n → ℝ) :
    let tr := fun (d : Finset (Fin n) → ℝ) (a b : Fin n → ℝ) (T : Finset (Fin n)) =>
      ∑ S : Finset (Fin n) with T⊆S,d S*(∏ i∈T,b i)*∏ i∈S \ T,a i
    tr (tr c m (fun _ => 1)) (fun i => -m i) (fun _ => 1)=c := by
  simpa using (affine_walsh_coefficient_transport c m (fun _ => 1)).2.2 (fun _ => one_ne_zero)
