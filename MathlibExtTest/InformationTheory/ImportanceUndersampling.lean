/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ImportanceUndersampling

open InformationTheory Finset Real

-- With one draw, set the slack to the divergence itself, so the sample-size cutoff is one.
example {X : Type*} [Fintype X] (p q : X → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (pn : ∑ x, p x = 1) (qn : ∑ x, q x = 1) :=
  importance_undersampling p q hp hq pn qn 1 (by decide)
    (∑ x, q x * log (q x / p x)) (1 / 2) (by constructor <;> norm_num) (by simp)
