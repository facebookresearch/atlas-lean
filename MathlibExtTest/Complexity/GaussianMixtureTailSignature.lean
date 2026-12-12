/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianMixtureTailSignature
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Filter Real
open scoped Topology

example (u m s v : ℝ) (ps : 0<s) (pv : 0<v) (ne : s≠v) :
    ¬Tendsto (fun x : ℝ => exp (-((x-u)^2)/(2*s))/exp (-((x-m)^2)/(2*v))) atTop (𝓝 1) := by
  obtain ⟨i,j,_,_,_,crit⟩ := gaussian_mixture_tail_signature (fun _ : Unit => (1:ℝ))
    (fun _ => u) (fun _ : Unit => (1:ℝ)) (fun _ => m) s v ps pv (fun _ => zero_lt_one)
    (fun _ => zero_lt_one)
  intro eq; apply ne; apply And.left (crit.mp ?_); simpa using eq
