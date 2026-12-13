/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LateMomentHomometricLaws
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- n=3: test the *histogram counts*, not evaluation of a generating function.
-- Integer weights correspond to the two positive laws, with common mass 48.
example :
    let a : Fin 5 → ℕ := ![3,9,15,19,2]
    let b : Fin 5 → ℕ := ![1,11,21,9,6]
    let H := fun (p : Fin 5 → ℕ) (k : ℤ) => ∑ i,∑ j,if (i.val:ℤ)-j.val=k then p i*p j else 0
    (∀ k : Fin 9,H a (k.val-4)=H b (k.val-4)) ∧
      (∑ i,a i*i.val^2)=(∑ i,b i*i.val^2) ∧ (∑ i,a i*i.val^3)≠(∑ i,b i*i.val^3) ∧
        a 0≠b 4 := by
  decide
