/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.HalpernShohamHorn

namespace Cslib.Logic.HalpernShohamHorn.Tests

private def iv (a b : ℕ) (h : a ≤ b) : NonemptyInterval ℕ := ⟨(a, b), h⟩

-- The strict relation table uses source and target asymmetrically.
example : Relation.after.Holds .strict (iv 0 1 (by decide)) (iv 1 2 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : Relation.begins.Holds .strict (iv 0 2 (by decide)) (iv 0 1 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : Relation.ends.Holds .strict (iv 0 2 (by decide)) (iv 1 2 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : Relation.during.Holds .strict (iv 0 3 (by decide)) (iv 1 2 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : Relation.later.Holds .strict (iv 0 1 (by decide)) (iv 2 3 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : Relation.overlaps.Holds .strict (iv 0 2 (by decide)) (iv 1 3 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : Relation.afterBar.Holds .strict (iv 1 2 (by decide)) (iv 0 1 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : Relation.beginsBar.Holds .strict (iv 0 1 (by decide)) (iv 0 2 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : Relation.endsBar.Holds .strict (iv 1 2 (by decide)) (iv 0 2 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : Relation.duringBar.Holds .strict (iv 1 2 (by decide)) (iv 0 3 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : Relation.laterBar.Holds .strict (iv 2 3 (by decide)) (iv 0 1 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : Relation.overlapsBar.Holds .strict (iv 1 3 (by decide)) (iv 0 2 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

-- Overlap, nesting, endpoint coincidence and a strict gap are different conditions.
example : ¬Relation.overlaps.Holds .strict (iv 0 1 (by decide)) (iv 1 2 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : ¬Relation.during.Holds .strict (iv 0 2 (by decide)) (iv 1 2 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : ¬Relation.ends.Holds .strict (iv 0 3 (by decide)) (iv 1 2 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : ¬Relation.later.Holds .strict (iv 0 1 (by decide)) (iv 1 2 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

-- Punctual sources are permitted, but the strict A and barred A require a proper target.
example : Relation.after.Holds .strict (iv 0 0 (by decide)) (iv 0 1 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : ¬Relation.afterBar.Holds .strict (iv 0 1 (by decide)) (iv 0 0 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : Relation.afterBar.Holds .strict (iv 1 1 (by decide)) (iv 0 1 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : ¬Relation.after.Holds .strict (iv 0 1 (by decide)) (iv 1 1 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : Relation.after.Holds .weak (iv 0 1 (by decide)) (iv 1 1 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

-- Relaxing comparisons does not drop the endpoint equality constraints.
example : ¬Relation.begins.Holds .weak (iv 0 2 (by decide)) (iv 1 2 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

-- Some relations are still not self-edges at proper intervals, even in weak mode.
example : ¬Relation.later.Holds .weak (iv 0 2 (by decide)) (iv 0 2 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

private def first : NonemptyInterval ℕ := iv 0 0 (by decide)
private def remote : NonemptyInterval ℕ := iv 1 2 (by decide)
private def val : Valuation ℕ Bool := fun p => if p then {remote} else ∅
private def strict : Semantics := fun _ => .strict
private def mixed : Semantics := fun r => if r = .later then .weak else .strict

-- A weak `later` can stay at a punctual interval without changing the `afterBar` mode.
example : (Literal.diamond .later .top : Literal Bool).SatisfiesAt mixed val first := by
  refine ⟨first, ?_, trivial⟩
  exact Relation.holds_weak_punctual_self .later 0

example : ¬(Literal.diamond .afterBar .top : Literal Bool).SatisfiesAt mixed val first := by
  rintro ⟨j, ⟨hj, hlt⟩, _⟩
  change j.snd = 0 at hj
  change j.fst < j.snd at hlt
  exact Nat.not_lt_zero _ (hj ▸ hlt)

example : (Literal.box .afterBar .bottom : Literal Bool).SatisfiesAt mixed val first := by
  rintro j ⟨hj, hlt⟩
  change j.snd = 0 at hj
  change j.fst < j.snd at hlt
  exact Nat.not_lt_zero _ (hj ▸ hlt)

-- The global clause can fail away from its evaluation interval.
example : ¬(Formula.clause [.atom true] .bottom : Formula Bool).SatisfiesAt strict val first := by
  intro h
  apply h remote
  intro p hp
  rcases List.mem_singleton.mp hp with rfl
  simp [Literal.SatisfiesAt, val]

example : ¬(Formula.clause [] (.atom true) : Formula Bool).SatisfiesAt strict val remote := by
  intro h
  have hn := h first (by simp)
  have he : first ≠ remote := by
    intro he
    have he' := congrArg (fun i : NonemptyInterval ℕ => i.fst) he
    change (0 : ℕ) = 1 at he'
    contradiction
  exact he (by simpa [Literal.SatisfiesAt, val] using hn)

example : (Formula.clause [.atom false] .bottom : Formula Bool).SatisfiesAt strict val remote := by
  intro j h
  have hj := h (.atom false) (by simp)
  simp [Literal.SatisfiesAt, val] at hj

-- All the premises must hold at the same interval, and both conjuncts are checked.
example : (Formula.clause [.atom true, .atom false] .bottom :
    Formula Bool).SatisfiesAt strict val first := by
  intro j h
  have hj := h (.atom false) (by simp)
  simp [Literal.SatisfiesAt, val] at hj

example : ¬(Formula.and (.literal .top) (.literal .bottom) :
    Formula Bool).SatisfiesAt strict val remote := by
  simp [Formula.SatisfiesAt, Literal.SatisfiesAt]

example : ¬(Formula.and (.literal .bottom) (.literal .top) :
    Formula Bool).SatisfiesAt strict val remote := by
  simp [Formula.SatisfiesAt, Literal.SatisfiesAt]

example : Formula.Satisfiable (fun (T : Type) _ => Nonempty T) strict (.literal (.atom true)) :=
  ⟨ℕ, inferInstance, inferInstance, val, remote, by simp [Formula.SatisfiesAt,
    Literal.SatisfiesAt, val]⟩

example : ¬Formula.Satisfiable (fun _ _ => False) strict (.literal (.top : Literal Bool)) := by
  rintro ⟨_, _, h, _⟩
  exact h

-- Core restrictions descend through conjunction; modal restrictions check the premise too.
example : (Formula.and (.clause [.atom true] .top)
    (.clause [.top, .atom false] .bottom) : Formula Bool).IsCore := by
  simp [Formula.IsCore]

example : ¬(Formula.and (.literal .top)
    (.clause [.top, .atom false] .top) : Formula Bool).IsCore := by
  simp [Formula.IsCore]

example : ¬(Formula.clause [] .top : Formula Bool).IsCore := by
  simp [Formula.IsCore]

example : ¬(Formula.clause [.diamond .after (.box .later .top)]
    .bottom : Formula Bool).InFragment .diamonds := by
  simp [Formula.InFragment, Literal.InFragment]

example : ¬(Formula.clause [.box .later .top] (.diamond .after .top) :
    Formula Bool).InFragment .boxes := by
  simp [Formula.InFragment, Literal.InFragment]

example : (Formula.clause [.box .later (.box .after .top)]
    .bottom : Formula Bool).InFragment .boxes := by
  simp [Formula.InFragment, Literal.InFragment]

-- Weak `later` can stay at the punctual origin, which has no strict `afterBar` successor.
example : (Literal.diamond .later (.box .afterBar .bottom)).SatisfiesAt mixed val first := by
  refine ⟨first, Relation.holds_weak_punctual_self .later 0, ?_⟩
  intro j hj
  have hzero : j.snd = 0 := hj.1
  have hpos : j.fst < j.snd := hj.2
  exact Nat.not_lt_zero j.fst (hzero ▸ hpos)

-- A shared endpoint does not satisfy a strict interior comparison. Each example keeps the
-- other endpoints in the order required by the relation.
example : ¬Relation.during.Holds .strict (iv 0 3 (by decide)) (iv 0 2 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : ¬Relation.overlaps.Holds .strict (iv 0 2 (by decide)) (iv 0 3 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : ¬Relation.overlaps.Holds .strict (iv 0 3 (by decide)) (iv 1 3 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : ¬Relation.duringBar.Holds .strict (iv 0 1 (by decide)) (iv 0 3 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : ¬Relation.duringBar.Holds .strict (iv 1 3 (by decide)) (iv 0 3 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : ¬Relation.overlapsBar.Holds .strict (iv 0 3 (by decide)) (iv 0 2 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : ¬Relation.overlapsBar.Holds .strict (iv 2 4 (by decide)) (iv 0 2 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : ¬Relation.overlapsBar.Holds .strict (iv 1 3 (by decide)) (iv 0 3 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

-- A shared endpoint is necessary for the begins and ends relations, and touching intervals
-- are not separated by a strict gap.
example : ¬Relation.beginsBar.Holds .strict (iv 1 2 (by decide)) (iv 0 3 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : ¬Relation.endsBar.Holds .strict (iv 1 2 (by decide)) (iv 0 3 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : ¬Relation.laterBar.Holds .strict (iv 2 3 (by decide)) (iv 1 2 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

-- Weak comparisons still do not replace the separate equality conditions.
example : ¬Relation.after.Holds .weak (iv 0 1 (by decide)) (iv 2 3 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : ¬Relation.afterBar.Holds .weak (iv 2 3 (by decide)) (iv 0 1 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : ¬Relation.ends.Holds .weak (iv 0 3 (by decide)) (iv 1 2 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : ¬Relation.beginsBar.Holds .weak (iv 1 2 (by decide)) (iv 0 3 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

example : ¬Relation.endsBar.Holds .weak (iv 1 2 (by decide)) (iv 0 3 (by decide)) := by
  simp [Relation.Holds, Comparison.rel, iv]

-- Unlike the implication in a clause, an initial condition is evaluated at the current world.
example : ¬(Formula.literal (.atom true) : Formula Bool).SatisfiesAt strict val first := by
  simp [Formula.SatisfiesAt, Literal.SatisfiesAt, val, first, remote, iv]

example : (Formula.literal (.diamond .after .top) : Formula Bool).IsCore := by
  simp [Formula.IsCore]

example : ¬(Formula.clause [.top, .top, .top] .bottom : Formula Bool).IsCore := by
  simp [Formula.IsCore]

example : ¬(Formula.and (.clause [] .top) (.literal .top) : Formula Bool).IsCore := by
  simp [Formula.IsCore]

example : ¬(Formula.literal (.diamond .after .top) : Formula Bool).InFragment .boxes := by
  simp [Formula.InFragment, Literal.InFragment]

example : ¬(Formula.and (.literal (.box .later .top)) (.literal .top) :
    Formula Bool).InFragment .diamonds := by
  simp [Formula.InFragment, Literal.InFragment]

example : ¬(Formula.and (.literal .top) (.literal (.box .later .top)) :
    Formula Bool).InFragment .diamonds := by
  simp [Formula.InFragment, Literal.InFragment]

example : ¬(Formula.clause [.box .later (.diamond .after .top)] .bottom :
    Formula Bool).InFragment .boxes := by
  simp [Formula.InFragment, Literal.InFragment]

example : (Formula.clause [.diamond .after .top] (.box .later .top) :
    Formula Bool).InFragment .both := by
  simp [Formula.InFragment, Literal.InFragment]

-- Discreteness requires immediate neighbors only at non-endpoints. Adjoining a top to ℕ
-- leaves the successor condition true, but the added point has no immediate predecessor.
example : IsDiscrete ℕ := by
  constructor
  · intro n _
    exact ⟨n + 1, Nat.lt_succ_self n, fun z hz₁ hz₂ => by omega⟩
  · intro n hn
    have hn0 : n ≠ 0 := fun he => hn (he.symm ▸ (fun z _ => Nat.zero_le z : IsMin (0 : ℕ)))
    exact ⟨n - 1, by omega, fun z hz₁ hz₂ => by omega⟩

example : ¬IsDiscrete (WithTop ℕ) := by
  rintro ⟨_, hp⟩
  have hmin : ¬IsMin (⊤ : WithTop ℕ) := fun h => WithTop.not_top_le_coe 0 (h le_top)
  obtain ⟨n, hn⟩ := hp ⊤ hmin
  obtain ⟨k, rfl⟩ := WithTop.ne_top_iff_exists.mp hn.1.ne
  exact hn.2 (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)) (WithTop.coe_lt_top _)

end Cslib.Logic.HalpernShohamHorn.Tests
