/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.TableauChase
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the tableau chase

All cases use three attributes with variables in `ℕ`. The tableau `q₀` has two rows agreeing
on attribute `0` only, with the summary outputting the variables of attributes `0` and `1` of
the first row. One case checks the fd rule for `0 → 1`, identifying the variables `1` and `3`;
another checks the jd rule for `⋈[{0, 1}, {0, 2}]`, adding the row `(0, 1, 4)`. A one-row
tableau is terminal, while `q₀` is not terminal for `0 → 1`.
-/

namespace Cslib.Databases.TableauChase.Tests

open Cslib.Databases Cslib.Databases.TableauChase

/-- The functional dependency `0 → 1` over three attributes. -/
def fd01 : Finset (FD (Fin 3)) := {⟨{0}, {1}⟩}

/-- The join dependency `⋈[{0, 1}, {0, 2}]` over three attributes. -/
def jd01 : Finset (JD (Fin 3)) := {⟨[{0, 1}, {0, 2}]⟩}

/-- Two free tuples that agree on attribute `0` and nowhere else; the summary outputs the
variables of attributes `0` and `1` of the first tuple. -/
def q₀ : TableauQuery (Fin 3) ℕ :=
  ⟨{![0, 1, 2], ![0, 3, 4]}, ![some 0, some 1, none]⟩

/-- The fd rule for `0 → 1` identifies the variables `1` and `3`, keeping the smaller one. -/
example : ChaseStep fd01 ∅ q₀ ⟨{![0, 1, 2], ![0, 1, 4]}, ![some 0, some 1, none]⟩ := by
  set θ : ℕ → ℕ :=
    TableauQuery.subst (max ((![0, 1, 2] : Fin 3 → ℕ) 1) ((![0, 3, 4] : Fin 3 → ℕ) 1))
      (min ((![0, 1, 2] : Fin 3 → ℕ) 1) ((![0, 3, 4] : Fin 3 → ℕ) 1)) with hθ
  have hall1 : ∀ i : Fin 3, (θ ∘ ![0, 1, 2]) i = ![0, 1, 2] i := by decide
  have e1 : θ ∘ ![0, 1, 2] = ![0, 1, 2] := funext hall1
  have hall2 : ∀ i : Fin 3, (θ ∘ ![0, 3, 4]) i = ![0, 1, 4] i := by decide
  have e2 : θ ∘ ![0, 3, 4] = ![0, 1, 4] := funext hall2
  have halls : ∀ a : Fin 3,
      ((![some 0, some 1, none] : Fin 3 → Option ℕ) a).map θ =
        ![some 0, some 1, none] a := by decide
  have es : (fun a => ((![some 0, some 1, none] : Fin 3 → Option ℕ) a).map θ) =
      ![some 0, some 1, none] := funext halls
  have hmap : q₀.map θ = ⟨{![0, 1, 2], ![0, 1, 4]}, ![some 0, some 1, none]⟩ := by
    unfold TableauQuery.map q₀
    rw [TableauQuery.mk.injEq]
    refine ⟨?_, ?_⟩
    · simp only [Finset.image_insert, Finset.image_singleton, e1, e2]
    · exact es
  rw [← hmap]
  exact ChaseStep.fd (f := ⟨{0}, {1}⟩) (a := 1) (u := ![0, 1, 2]) (v := ![0, 3, 4])
    (by decide) (by decide) (by simp [q₀]) (by simp [q₀]) (by decide) (by decide)

/-- The jd rule for `⋈[{0, 1}, {0, 2}]` adds the free tuple `(0, 1, 4)`. -/
example : ChaseStep ∅ jd01 q₀
    ⟨{![0, 1, 4], ![0, 1, 2], ![0, 3, 4]}, ![some 0, some 1, none]⟩ := by
  refine ChaseStep.jd (j := ⟨[{0, 1}, {0, 2}]⟩) (u := ![0, 1, 4]) (by decide) ?_ ?_
  · simp only [q₀, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_⟩ <;> intro h
    · exact absurd (congrFun h 2) (by decide)
    · exact absurd (congrFun h 1) (by decide)
  · intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · refine ⟨![0, 1, 2], by simp [q₀], ?_⟩
      intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> rfl
    · refine ⟨![0, 3, 4], by simp [q₀], ?_⟩
      intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> rfl

/-- A one-tuple tableau satisfies both dependencies, so it is terminal. -/
example : IsTerminal fd01 jd01 (⟨{![0, 1, 2]}, ![some 0, some 1, none]⟩ :
    TableauQuery (Fin 3) ℕ) := by
  have hJ : ∀ j ∈ jd01, j.IsOver Finset.univ := by simp only [JD.IsOver]; decide
  refine (isTerminal_iff_satisfies hJ _).mpr ⟨?_, ?_⟩
  · intro f hf
    simp only [fd01, Finset.mem_singleton] at hf
    subst hf
    simp only [FD.HoldsIn, Finset.mem_coe]
    decide
  · intro j hj
    simp only [jd01, Finset.mem_singleton] at hj
    subst hj
    decide

/-- The tableau `q₀` is not terminal for `0 → 1`. -/
example : ¬ IsTerminal fd01 ∅ q₀ := by
  intro h
  exact h _ (ChaseStep.fd (f := ⟨{0}, {1}⟩) (a := 1) (u := ![0, 1, 2]) (v := ![0, 3, 4])
    (by decide) (by decide) (by simp [q₀]) (by simp [q₀]) (by decide) (by decide))

/-- The `fd01` chase step on `q₀` preserves answers on a concrete satisfying relation. -/
example : (q₀.map (TableauQuery.subst 3 1)).answers
    ({![some 0, some 1, some 2]} : Finset (Tuple (Fin 3) ℕ)) =
    q₀.answers {![some 0, some 1, some 2]} := by
  have hstep : ChaseStep fd01 jd01 q₀ (q₀.map (TableauQuery.subst 3 1)) :=
    ChaseStep.fd (f := ⟨{0}, {1}⟩) (a := 1) (u := ![0, 1, 2]) (v := ![0, 3, 4])
      (by decide) (by decide) (by simp [q₀]) (by simp [q₀]) (by decide) (by decide)
  refine hstep.answers_eq ?_ ?_ ?_
  · simp only [IsOver, Tuple.IsOver]
    decide
  · decide
  · decide

/-- Chasing `q₀` by the `fd01` step preserves answers on a concrete satisfying relation. -/
example : (q₀.map (TableauQuery.subst 3 1)).answers
    ({![some 0, some 1, some 2]} : Finset (Tuple (Fin 3) ℕ)) =
    q₀.answers {![some 0, some 1, some 2]} := by
  have hstep : ChaseStep fd01 jd01 q₀ (q₀.map (TableauQuery.subst 3 1)) :=
    ChaseStep.fd (f := ⟨{0}, {1}⟩) (a := 1) (u := ![0, 1, 2]) (v := ![0, 3, 4])
      (by decide) (by decide) (by simp [q₀]) (by simp [q₀]) (by decide) (by decide)
  refine answers_eq_of_reflTransGen (Relation.ReflTransGen.single hstep) ?_ ?_ ?_
  · simp only [IsOver, Tuple.IsOver]
    decide
  · decide
  · decide

/-- The chase for `fd01` and `jd01` terminates. -/
example : WellFounded (fun q' q : TableauQuery (Fin 3) ℕ => ChaseStep fd01 jd01 q q') := by
  have hJ : ∀ j ∈ jd01, j.IsOver Finset.univ := by simp only [JD.IsOver]; decide
  exact chaseStep_wellFounded hJ

/-- No infinite `fd01`/`jd01` chasing sequence starts at `q₀`. -/
example : ¬ ∃ s : ℕ → TableauQuery (Fin 3) ℕ,
    s 0 = q₀ ∧ ∀ n, ChaseStep fd01 jd01 (s n) (s (n + 1)) := by
  have hJ : ∀ j ∈ jd01, j.IsOver Finset.univ := by simp only [JD.IsOver]; decide
  exact not_exists_infinite_chasingSequence hJ q₀

/-- Chasing `q₀` reaches a terminal query; the `fd01` step already reaches one. -/
example : (∃ q', Relation.ReflTransGen (ChaseStep fd01 jd01) q₀ q' ∧
    IsTerminal fd01 jd01 q') ∧
    IsTerminal fd01 jd01 ⟨{![0, 1, 2], ![0, 1, 4]}, ![some 0, some 1, none]⟩ := by
  have hJ : ∀ j ∈ jd01, j.IsOver Finset.univ := by simp only [JD.IsOver]; decide
  obtain ⟨q₁, hrt, hterm⟩ := exists_terminal hJ q₀
  refine ⟨⟨q₁, hrt, hterm⟩, ?_⟩
  refine (isTerminal_iff_satisfies hJ _).mpr ⟨?_, ?_⟩
  · intro f hf
    simp only [fd01, Finset.mem_singleton] at hf
    subst hf
    simp only [FD.HoldsIn, Finset.mem_coe]
    decide
  · intro j hj
    simp only [jd01, Finset.mem_singleton] at hj
    subst hj
    decide

/-- A distinguished variable of `q₀` stays distinguished under the `fd01` substitution. -/
example : (q₀.map (TableauQuery.subst 3 1)).IsDistinguished
    (TableauQuery.subst 3 1 0) := by
  refine TableauQuery.IsDistinguished.map (TableauQuery.subst 3 1) ⟨0, ?_⟩
  decide

end Cslib.Databases.TableauChase.Tests
