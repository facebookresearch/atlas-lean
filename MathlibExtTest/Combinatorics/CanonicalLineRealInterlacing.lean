/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CanonicalLineRealInterlacing

open Filter MetaMathlibExt Polynomial

noncomputable section

-- There are no left root positions in degree zero.
example : RealInterlaces (1 : Polynomial ℝ) X := by
  refine coefficientwise_limit_interlaces (fun _ => 1) (fun _ => X) 1 X
    ?_ ?_ (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds)
    one_ne_zero X_ne_zero (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ => rfl) ?_
  · intro _
    simp [HasOnlyRealRoots]
  · intro _
    simp [HasOnlyRealRoots]
  · intro _
    refine ⟨one_ne_zero, X_ne_zero, by simp, [], [0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ListInterlaces]

-- A repeated right root must appear twice, and both adjacent inequalities can be equalities.
example : RealInterlaces (X : Polynomial ℝ) (X ^ 2) := by
  refine coefficientwise_limit_interlaces (fun _ => X) (fun _ => X ^ 2) X (X ^ 2)
    ?_ ?_ (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds)
    X_ne_zero (pow_ne_zero _ X_ne_zero) (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ => rfl) ?_
  · intro _
    simp [HasOnlyRealRoots]
  · intro _
    simp [HasOnlyRealRoots]
  · intro _
    refine ⟨X_ne_zero, pow_ne_zero _ X_ne_zero, by simp, [0], [0, 0],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [ListInterlaces, two_nsmul]
    simpa only [Multiset.coe_singleton] using (Multiset.cons_coe (0 : ℝ) [0]).symm
