/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PoissonEmptySingletonBitSwitch
import Mathlib.Tactic

open InformationTheory Real

-- At mean three, reporting a singleton is strictly better than reporting emptiness.
example : let p := fun t : ℝ => exp (-t); let q := fun t : ℝ => t*exp (-t)
    let I := fun (f : ℝ → ℝ) t => (deriv f t)^2/(f t*(1-f t))
    I p 3<I q 3 := by
  intro p q I
  obtain ⟨c,ci,_,law⟩ := poisson_empty_singleton_bit_switch
  exact ((law 3 (by norm_num)).2.1).mpr ci.2
