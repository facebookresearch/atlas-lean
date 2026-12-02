/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Data.Finset.Insert
public import MathlibExt.Logic.PositiveRelevant.Correspondence

/-! # Positive relevant logic: countermodels and boundary cases -/

namespace MathlibExt.Logic.PositiveRelevant.Tests

private abbrev p := Formula.atom 0
private abbrev q := Formula.atom 1

-- An empty-set-only assignment on finite sets need not persist along inclusion.
private def onlyEmpty : (semilatticeFrame (Finset ℕ)).Valuation :=
  semilatticeValuation fun _ => {∅}

example : (semilatticeFrame (Finset ℕ)).Sat onlyEmpty p ∅ := rfl

example : ¬ (semilatticeFrame (Finset ℕ)).Sat onlyEmpty p {0} := by
  change ¬ ({0} : Finset ℕ) = ∅
  decide

-- Identity is valid at the normal point but can fail at the nonnormal point {0},
-- even though its antecedent is false there. Implication is not material implication.
example : (semilatticeFrame (Finset ℕ)).Valid (.imp p p) :=
  ((semilatticeFrame _).valid_imp_iff _ _).2 fun _ _ hp => hp

example : ¬ (semilatticeFrame (Finset ℕ)).Sat onlyEmpty (.imp p p) {0} := by
  intro h
  have ha := (semilattice_sat_imp onlyEmpty p p {0}).1 h ∅ rfl
  change ({0} : Finset ℕ) ∪ ∅ = ∅ at ha
  exact (by decide : ¬ ({0} : Finset ℕ) ∪ ∅ = ∅) ha

-- The two E schemes are distinct, and neither is assertion.
example (a b : Formula) : Scheme.elimE.form a b p = .imp (.imp (.imp a a) b) b := rfl
example (a b : Formula) : Scheme.meetE.form a b p =
    .imp (.conj a.box b.box) (.imp (.imp (.conj a b) (.conj a b)) (.conj a b)) := rfl
example : ¬ System.t.includes .meetE ∧ System.e.includes .meetE ∧ ¬ System.e.includes .assertion :=
  by simp [System.includes]

example : Derives .twj (.conj (.imp p p) (.imp q q)) :=
  .adj (.mp (.ax .id trivial p p p) (.ax .id trivial (.imp p p) p p)) (.ax .id trivial q p p)

-- TWJ⁺ correspondence is stronger than soundness: theorem validity forces each frame law.
example {K : Type*} (F : Frame K) (h : ∀ a, Derives .twj a → F.Valid a)
    {x y z u v : K} (hxy : F.rel x y u) (huz : F.rel u z v) :
    ∃ w, F.rel y z w ∧ F.rel x w v := (F.twj_frame_iff.2 h).prefixing hxy huz

-- On the two-point right-projection frame every product x · y is {y}. Only false is normal.
private def projectionData : FrameData Bool := ⟨fun _ y z => y = z, {false}⟩

private theorem projection_below {x y : Bool} : projectionData.below x y ↔ x = y := by
  change (∃ n : Bool, n ∈ ({false} : Set Bool) ∧ x = y) ↔ _
  simp

private def projectionFrame : Frame Bool where
  toFrameData := projectionData
  refl _ := projection_below.2 rfl
  trans h k := projection_below.2 ((projection_below.1 h).trans (projection_below.1 k))
  normal_up hn h := projection_below.1 h ▸ hn
  weaken hr _ hy hz := (projection_below.1 hy).trans (hr.trans (projection_below.1 hz))

private theorem projection_t : projectionFrame.ForSystem .t := by
  constructor
  · exact fun _ y _ hr => ⟨y, rfl, hr⟩
  · exact fun _ _ _ z _ _ hw => ⟨z, rfl, hw⟩
  · exact fun _ _ _ z _ _ hw => ⟨z, rfl, hw⟩
  · exact fun _ _ => rfl
  · exact fun _ _ y _ hr => ⟨y, rfl, hr⟩
  · simp [System.includes]
  · simp [System.includes]

-- Implication means global entailment at every point, so □a means truth everywhere.
private theorem projection_imp (V : projectionFrame.Valuation) (a b : Formula) (x : Bool) :
    projectionFrame.Sat V (.imp a b) x ↔ ∀ y, projectionFrame.Sat V a y →
      projectionFrame.Sat V b y := by
  constructor
  · exact fun h y hy => h (y := y) rfl hy
  · rintro h y z (rfl : y = z) hy
    exact h y hy

private theorem projection_box (V : projectionFrame.Valuation) (a : Formula) (x : Bool) :
    projectionFrame.Sat V a.box x ↔ ∀ y, projectionFrame.Sat V a y := by
  rw [Formula.box, projection_imp]
  exact ⟨fun h y => h y ((projection_imp V a a y).2 (fun _ ha => ha)), fun h y _ => h y⟩

private theorem projection_e {a : Formula} (d : Derives .e a) : projectionFrame.Valid a := by
  apply projectionFrame.valid_of_derives (L := .e) ?_ d
  intro s hs
  by_cases ht : System.t.includes s
  · exact projectionFrame.validScheme_of_forSystem projection_t s ht
  cases s <;> simp_all [System.includes]
  case elimE =>
    intro a b c
    apply (projectionFrame.valid_imp_iff _ _).2
    intro V x hx
    exact (projection_imp V _ b x).1 hx x ((projection_imp V a a x).2 (fun _ ha => ha))
  case meetE =>
    intro a b c
    apply (projectionFrame.valid_imp_iff _ _).2
    intro V x hx
    exact (projection_box V (.conj a b) x).2 fun y =>
      ⟨(projection_box V a x).1 hx.1 y, (projection_box V b x).1 hx.2 y⟩

/-- Every positive E⁺ theorem holds under every valuation at every normal point of this frame,
yet its nonnormal point has no right normal witness. -/
public theorem positiveE_without_rightNormal : ∃ F : Frame Bool,
    (∀ a, Derives .e a → F.Valid a) ∧ ¬ ∃ n ∈ F.normal, F.rel true n true := by
  refine ⟨projectionFrame, fun _ => projection_e, ?_⟩
  rintro ⟨n, hn, hr⟩
  exact Bool.noConfusion ((show n = false from hn).symm.trans (show n = true from hr))

end MathlibExt.Logic.PositiveRelevant.Tests
