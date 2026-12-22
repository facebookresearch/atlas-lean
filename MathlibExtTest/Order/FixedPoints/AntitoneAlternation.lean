/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.FixedPoints.AntitoneAlternation

open OrderHom

private theorem negAntitone : Antitone (fun p : Prop => ¬ p) :=
  fun _ _ h hn hp => hn (h hp)

-- The negation map has a two-cycle, so its square has distinct extremal fixed points.
example : (antitoneRoundTrip negAntitone negAntitone).lfp ≠
    (antitoneRoundTrip negAntitone negAntitone).gfp := by
  intro eq
  have h := (antitoneSquare_lfp_eq_gfp_iff negAntitone).mp eq False (by simp)
  exact (Eq.mp h not_false)

private def constantFalse (_ : Prop) : Prop := False
private theorem constantAntitone : Antitone constantFalse := fun _ _ _ h => h

-- The constant opposite example has no nontrivial two-cycle and one fixed point.
example : ∃! p : Prop, constantFalse p = p :=
  existsUnique_fixedPoint_of_no_twoCycle constantAntitone (fun _ h => h)

private def negateFirst (p : Prop × Prop) : Prop := ¬ p.1
private def pairWithNegation (p : Prop) : Prop × Prop := (¬ p, False)
private theorem negateFirstAntitone : Antitone negateFirst :=
  fun _ _ h => negAntitone h.1
private theorem pairAntitone : Antitone pairWithNegation :=
  fun _ _ h => ⟨negAntitone h, fun hf => hf⟩

-- The maps have different carriers and are not inverse on the whole product.
example : negateFirst (antitoneRoundTrip negateFirstAntitone pairAntitone).lfp =
    (antitoneRoundTrip pairAntitone negateFirstAntitone).gfp :=
  map_lfp_antitoneRoundTrip negateFirstAntitone pairAntitone

example : (antitoneRoundTrip negateFirstAntitone pairAntitone).lfp ≤ (True, False) ∧
    False ≤ (antitoneRoundTrip pairAntitone negateFirstAntitone).gfp := by
  have h := antitoneRoundTrip_bounds negateFirstAntitone pairAntitone
    (x := (True, False)) (y := False) (by simp [negateFirst]) (by simp [pairWithNegation])
  exact ⟨h.1, h.2.2.2⟩
