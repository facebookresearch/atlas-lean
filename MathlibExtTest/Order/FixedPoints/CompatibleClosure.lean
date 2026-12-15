/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.FixedPoints.CompatibleClosure

private def fillSecond : Prop × Prop →o Prop × Prop :=
  ⟨fun v => (v.1, True), fun _ _ h => ⟨h.1, id⟩⟩

private def readSecond (P : Prop) : Prop × Prop →o Prop × Prop :=
  ⟨fun v => (v.2, P), fun _ _ h => ⟨h.2, id⟩⟩

private theorem fill_extensive (v : Prop × Prop) : v ≤ fillSecond v :=
  ⟨id, fun _ => trivial⟩

private theorem fill_idem_le (v : Prop × Prop) : fillSecond (fillSecond v) ≤ fillSecond v :=
  le_rfl

private theorem compatible (v : Prop × Prop) :
    fillSecond (readSecond True v) ≤ readSecond True (fillSecond v) :=
  ⟨fun _ => trivial, id⟩

-- The seed is not ordinarily post-fixed, but is post-fixed after filling the second coordinate.
example : ¬ ((True, False) ≤ readSecond True (True, False)) := fun h => h.1 trivial

example : fillSecond (True, False) ≤ (readSecond True).gfp := by
  apply OrderHom.apply_le_gfp_of_postfixed_upto (readSecond True) fillSecond compatible fill_idem_le
  exact ⟨id, False.elim⟩

example : ((readSecond True).comp fillSecond).gfp = (readSecond True).gfp :=
  OrderHom.gfp_comp_of_compatible_closure _ _ compatible fill_extensive fill_idem_le

-- Without compatibility, even this same extensive idempotent map can enlarge the fixed point.
example : ((readSecond False).comp fillSecond).gfp ≠ (readSecond False).gfp := by
  intro equal
  have seed : (True, False) ≤ ((readSecond False).comp fillSecond).gfp :=
    ((readSecond False).comp fillSecond).le_gfp le_rfl
  rw [equal] at seed
  have post := (readSecond False).map_gfp.ge
  exact post.2 (post.1 (seed.1 trivial))
