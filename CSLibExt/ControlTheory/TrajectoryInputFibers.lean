/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Input fibers of a prescribed state run

After fixing the entire state run, each step can choose its input independently. An input
is eligible at a step precisely when it is permitted there and yields the prescribed next
state. Thus the type of all permitted realizing streams is a dependent product of the
one-step fibers, provided the run starts at the specified state.
-/

@[expose] public section

namespace ControlTheory

variable {X U : Type*}

/-- The permitted inputs that realize the prescribed transition at time `n`. -/
def trajectoryInputFiber (S : Cslib.FLTS X U) (run : ℕ → X)
    (permit : ℕ → U → Prop) (n : ℕ) : Type _ :=
  {u : U // S.tr (run n) u = run (n + 1) ∧ permit n u}

private theorem realizes_iff_steps (S : Cslib.FLTS X U) {x : X} {run : ℕ → X}
    (start : run 0 = x) (u : ℕ → U) :
    run = trajectory S x u ↔ ∀ n, S.tr (run n) (u n) = run (n + 1) := by
  constructor
  · rintro rfl n
    exact (trajectory_succ S x u n).symm
  · intro h
    exact eq_trajectory_of_recurrence S x u start fun n => (h n).symm

/-- A realizing stream is exactly a choice from each one-step fiber. The equivalence does
not introduce any default input, even if some fibers are empty. -/
def trajectoryInputFiberEquiv (S : Cslib.FLTS X U) {x : X} (run : ℕ → X)
    (start : run 0 = x) (permit : ℕ → U → Prop) :
    {u : ℕ → U // run = trajectory S x u ∧ ∀ n, permit n (u n)} ≃
      (∀ n, trajectoryInputFiber S run permit n) where
  toFun u n := ⟨u.val n, by
    have update := (trajectory_succ S x u.val n).symm
    rw [← u.property.1] at update
    exact update, u.property.2 n⟩
  invFun v := ⟨fun n => (v n).val,
    eq_trajectory_of_recurrence S x _ start fun n => (v n).property.1.symm,
    fun n => (v n).property.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv v := funext fun n => Subtype.ext rfl

/-- A prescribed state stream has a permitted realizing input if and only if its start is
correct and every step has a permitted input for the prescribed successor. -/
theorem exists_trajectoryInput_iff (S : Cslib.FLTS X U) (x : X) (run : ℕ → X)
    (permit : ℕ → U → Prop) :
    (∃ u : ℕ → U, run = trajectory S x u ∧ ∀ n, permit n (u n)) ↔
      run 0 = x ∧ ∀ n, ∃ a, S.tr (run n) a = run (n + 1) ∧ permit n a := by
  constructor
  · rintro ⟨u, h, allowed⟩
    have start := (congrFun h 0).trans (trajectory_zero S x u)
    exact ⟨start, fun n => ⟨u n, (realizes_iff_steps S start u).mp h n, allowed n⟩⟩
  · rintro ⟨start, nonemptyFiber⟩
    choose u hu using nonemptyFiber
    exact ⟨u, (realizes_iff_steps S start u).mpr fun n => (hu n).1, fun n => (hu n).2⟩

/-- Unique realization requires a correct start and exactly one eligible input at each
step. If a different eligible input exists at one step, it gives a second realizing stream. -/
theorem existsUnique_trajectoryInput_iff (S : Cslib.FLTS X U) (x : X) (run : ℕ → X)
    (permit : ℕ → U → Prop) :
    (∃! u : ℕ → U, run = trajectory S x u ∧ ∀ n, permit n (u n)) ↔
      run 0 = x ∧ ∀ n, ∃! a, S.tr (run n) a = run (n + 1) ∧ permit n a := by
  constructor
  · rintro ⟨u, ⟨realizes, allowed⟩, unique⟩
    have start := (congrFun realizes 0).trans (trajectory_zero S x u)
    have steps := (realizes_iff_steps S start u).mp realizes
    refine ⟨start, fun n => ⟨u n, ⟨steps n, allowed n⟩, ?_⟩⟩
    intro a ha
    let v (j : ℕ) := if j = n then a else u j
    have all (j : ℕ) : S.tr (run j) (v j) = run (j + 1) ∧ permit j (v j) := by
      by_cases e : j = n
      · subst j
        simpa [v] using ha
      · simpa [v, e] using And.intro (steps j) (allowed j)
    have same := unique v ⟨(realizes_iff_steps S start v).mpr fun j => (all j).1,
      fun j => (all j).2⟩
    simpa [v] using congrFun same n
  · rintro ⟨start, unique⟩
    choose u hu least using unique
    refine ⟨u, ⟨(realizes_iff_steps S start u).mpr fun n => (hu n).1, fun n => (hu n).2⟩, ?_⟩
    rintro v ⟨realizes, allowed⟩
    exact funext fun n => least n (v n) ⟨(realizes_iff_steps S start v).mp realizes n, allowed n⟩

end ControlTheory
