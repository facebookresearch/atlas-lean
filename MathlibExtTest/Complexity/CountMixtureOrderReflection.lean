/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CountMixtureOrderReflection
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open scoped Topology unitInterval
open Filter

example {A B : Type*} [Fintype A] [Fintype B] (w : A → ℝ) (v : B → ℝ)
    (p : A → I) (q : B → I) (f : C(I,ℝ)) (mf : Monotone f)
    (strict : (∑ j,v j*f (q j)) < ∑ i,w i*f (p i)) :
    ∃ n : ℕ, (∑ j,v j*(∑ l : Fin (n+1),bernstein n l (q j)*f (bernstein.z l))) <
      ∑ i,w i*(∑ l : Fin (n+1),bernstein n l (p i)*f (bernstein.z l)) := by
  exact ((count_mixture_order_reflection w v p q id tendsto_id).2 f mf strict).exists
