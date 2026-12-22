/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoResolventStrengthInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (u v : ℝ) (b : Fin 3 → ℝ) (pu : 0<u) (uv : u<v)
    (y : ∀ i,b i/(1+u*(i:ℕ))=(![3,4,5] : Fin 3 → ℝ) i/(1+(i:ℕ)))
    (z : ∀ i,b i/(1+v*(i:ℕ))=(![3,4,5] : Fin 3 → ℝ) i/(1+3*(i:ℕ))) :
    u=1 ∧ v=3 ∧ b 0=3 ∧ b 2=5 := by
  let a : Fin 3 → ℝ := ![3,4,5]
  have h := two_resolvent_strength_inverse (fun i : Fin 3 => i.val) a 1 3 zero_lt_one
    (by norm_num) 1 (by decide) (by norm_num [a])
  obtain ⟨ut,vs,ba⟩ := (h.1.mpr ⟨2,by norm_num [a],by decide,by decide⟩) u v b
    ⟨pu,uv,by funext i; simpa [a] using y i,funext z⟩
  exact ⟨ut,vs,by simp [ba,a],by simp [ba,a]⟩
