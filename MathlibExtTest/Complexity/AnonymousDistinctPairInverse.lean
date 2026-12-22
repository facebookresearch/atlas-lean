/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AnonymousDistinctPairInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Four labels can be insufficient: these are unnormalized positive source masses.
-- Normalizing each source and conditioning on unequal labels leaves the same six
-- unordered frequencies, although the second pair contains no uniform source.
example :
    let p := (![1,2,3,4] : Fin 4 → ℚ); let q := fun _ : Fin 4 => (1:ℚ)
    let P := (![1,3/4,7/9,7/8] : Fin 4 → ℚ)
    let Q := (![2/7,39/14,34/9,19/4] : Fin 4 → ℚ)
    let cell := fun (u v : Fin 4 → ℚ) i j => u i*v j+v i*u j
    (∀ i j,i≠j → cell p q i j=cell P Q i j) ∧ P 0≠P 1 ∧ Q 0≠Q 1 ∧
      cell p q 0 0≠cell P Q 0 0 := by
  intro p q P Q cell; refine ⟨?_,by norm_num [P],by norm_num [Q],by norm_num [p,q,P,Q,cell]⟩
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [p,q,P,Q,cell]
