/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Bisimulation

/-!
# Accessibility under bisimulation

Lean's `Acc r w` recurses over predecessors for `r`. To reason about a run that follows
outgoing edges of a Kripke model, use the reverse of its edge relation. Bisimulation
preserves this forward accessibility at related worlds, without requiring either model
to be finite. Coverage of both world types gives a global well-foundedness equivalence.
-/

@[expose] public section

namespace Cslib.Modal.Bisimulation

universe u v a

variable {W : Type u} {V : Type v} {Atom : Type a}
  {M : KripkeModel W Atom} {N : KripkeModel V Atom} {R : W → V → Prop}

private theorem transferAcc {r : W → W → Prop} {s : V → V → Prop}
    (lift : ∀ w v v', R w v → s v v' → ∃ w', r w w' ∧ R w' v')
    (w : W) (h : Acc (fun x y => r y x) w) :
    ∀ v, R w v → Acc (fun x y => s y x) v := by
  induction h with
  | intro w _ ih =>
    intro v related
    refine Acc.intro v fun v' edge => ?_
    obtain ⟨w', step, related'⟩ := lift w v v' related edge
    exact ih w' step v' related'

/-- At two related worlds, accessibility along outgoing edges agrees. -/
theorem acc_successors_iff (h : Bisimulation M N R) {w : W} {v : V} (related : R w v) :
    Acc (fun x y => M.rel y x) w ↔ Acc (fun x y => N.rel y x) v := by
  constructor
  · intro hw
    exact transferAcc (R := R) (r := M.rel) (s := N.rel)
      (fun _ _ _ hr edge => h.back hr edge) w hw v related
  · intro hv
    exact transferAcc (R := fun y x => R x y) (r := N.rel) (s := M.rel)
      (fun _ _ _ hr edge => h.forth hr edge) v hv w related

/-- If the bisimulation covers every world of both models, their reversed edge relations
are well-founded together. -/
theorem wellFounded_successors_iff (h : Bisimulation M N R)
    (left : ∀ w, ∃ v, R w v) (right : ∀ v, ∃ w, R w v) :
    WellFounded (fun x y => M.rel y x) ↔ WellFounded (fun x y => N.rel y x) := by
  constructor
  · intro wf
    refine ⟨fun v => ?_⟩
    obtain ⟨w, related⟩ := right v
    exact (h.acc_successors_iff related).mp (wf.apply w)
  · intro wf
    refine ⟨fun w => ?_⟩
    obtain ⟨v, related⟩ := left w
    exact (h.acc_successors_iff related).mpr (wf.apply v)

end Cslib.Modal.Bisimulation
