/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.InclusionDependencyChase
import Mathlib.Tactic.FinCases

/-!
# Tests for the chase for inclusion dependencies

On the schema of `INDChase.InfiniteExample`, one relation `R` with two positions, the dependency
`R[1] ⊆ R[1]` has a chase of one step from `{R(a, b)}`: it adds `R(a, x)`, and the fresh variable
`x` depends only on the projected tuple `(a)`, so applying the dependency to `R(a, x)` gives
`R(a, x)` again and the chase stops. The zero-step sequence is not a chase sequence, and the
result satisfies the dependency and is a result of the chase. The infinite example `R[2] ⊆ R[1]`
is checked in the library.
-/

namespace Cslib.Databases.INDChase.Tests

open InfiniteExample

/-- The dependency `R[1] ⊆ R[1]`, position `0` on both sides. -/
def self₀ : IND schema :=
  ⟨(), (), 1, ⟨fun _ => (0 : Fin 2), fun _ _ _ => Subsingleton.elim _ _⟩,
    ⟨fun _ => (0 : Fin 2), fun _ _ _ => Subsingleton.elim _ _⟩⟩

/-- The constant `a`. -/
def a : Term schema Bool Empty := .input (.inl false)

/-- The constant `b`. -/
def b : Term schema Bool Empty := .input (.inl true)

/-- The fresh variable `x` for `self₀`, position `1` and the projected tuple `(a)`. -/
def x : Term schema Bool Empty := .fresh self₀ (1 : Fin 2) fun _ => a

/-- The atom `R(s, t)`. -/
def R (s t : Term schema Bool Empty) : Atom schema (Term schema Bool Empty) :=
  ⟨(), (![s, t] : Fin 2 → Term schema Bool Empty)⟩

theorem R_eq_iff {s t s' t' : Term schema Bool Empty} : R s t = R s' t' ↔ s = s' ∧ t = t' := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩
  have h' := mk_eq_mk_iff.mp h
  exact ⟨congrFun h' (0 : Fin 2), congrFun h' (1 : Fin 2)⟩

theorem mk_eq_R (ū : schema.Attr self₀.source → Term schema Bool Empty) :
    (⟨self₀.source, ū⟩ : Atom schema (Term schema Bool Empty)) =
      R (ū (0 : Fin 2)) (ū (1 : Fin 2)) := by
  refine mk_eq_mk_iff.mpr (funext fun i => ?_)
  change Fin 2 at i
  fin_cases i <;> rfl

/-- `new(R[1] ⊆ R[1], (s, t)) = R(s, x_s)`, whatever `t` is. -/
theorem newAtom_self₀ (ū : schema.Attr self₀.source → Term schema Bool Empty) :
    newAtom self₀ ū = R (ū (0 : Fin 2)) (.fresh self₀ (1 : Fin 2) fun _ => ū (0 : Fin 2)) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun ℓ => ?_))
  change Fin 2 at ℓ
  fin_cases ℓ
  · exact newAtom_snd_rhs self₀ ū ⟨0, Nat.one_pos⟩
  · exact newAtom_snd_of_not_mem self₀ ū (ℓ := (1 : Fin 2))
      fun _ h => absurd h (by decide : (0 : Fin 2) ≠ 1)

theorem x_ne_b : x ≠ b := by simp [x, b]

/-- The set `{R(a, b)}` of the starting atoms. -/
theorem atomsOf_start : atomsOf start = {R a b} := by
  rw [← chain_zero]
  ext A
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain rfl : k = 0 := by omega
    rfl
  · rintro rfl
    exact ⟨0, le_rfl, R_eq_iff.mpr ⟨rfl, rfl⟩⟩

/-- The tuple `(a, b)`. -/
def ab : schema.Attr self₀.source → Term schema Bool Empty := ![a, b]

/-- The sets `{R(a, b)}` and `{R(a, b), R(a, x)}` of the chase. -/
def sets : ℕ → Set (Atom schema (Term schema Bool Empty))
  | 0 => {R a b}
  | _ + 1 => {R a b, R a x}

theorem mem_sets_one {ū : schema.Attr self₀.source → Term schema Bool Empty}
    (h : (⟨self₀.source, ū⟩ : Atom schema (Term schema Bool Empty)) ∈ sets 1) :
    ū (0 : Fin 2) = a := by
  rw [mk_eq_R] at h
  rcases h with h | h <;> exact (R_eq_iff.mp h).1

/-- **A chase that stops after one step.** -/
def oneStep : FiniteChaseSequence {self₀} start where
  arity_pos σ hσ := by
    obtain rfl : σ = self₀ := hσ
    exact Nat.one_pos
  length := 1
  sets := sets
  sets_zero := atomsOf_start.symm
  step i hi := by
    obtain rfl : i = 0 := by omega
    refine ⟨self₀, rfl, ab, ⟨?_, ?_⟩, ?_⟩
    · exact (mk_eq_R _).trans rfl
    · rw [newAtom_self₀]
      intro h
      exact x_ne_b (R_eq_iff.mp h).2
    · rw [newAtom_self₀]
      change ({R a b, R a x} : Set _) = {R a x, R a b}
      exact Set.pair_comm _ _
  terminal σ hσ ū hū := by
    obtain rfl : σ = self₀ := hσ
    rw [newAtom_self₀, mem_sets_one hū]
    exact Or.inr rfl

/-- The result is `{R(a, b), R(a, x)}`, and it satisfies `R[1] ⊆ R[1]`. -/
example : oneStep.result = {R a b, R a x} := rfl

example : HoldsIn self₀ oneStep.result := oneStep.holdsIn_result rfl

/-- The starting set is not saturated: no chase sequence of `{R(a, b)}` under `R[1] ⊆ R[1]` has
zero steps, as `R(a, x)` is missing. -/
example (s : FiniteChaseSequence {self₀} start) : s.length ≠ 0 := by
  intro h
  have hterm := s.terminal self₀ rfl ab
  rw [h, s.sets_zero, atomsOf_start, newAtom_self₀] at hterm
  have := hterm ((mk_eq_R _).trans rfl)
  exact x_ne_b (R_eq_iff.mp this).2

/-- A dependency of arity zero is excluded: there is no chase sequence for a set containing one. -/
example (σ : IND schema) (hσ : σ.arity = 0) (s : FiniteChaseSequence {σ} start) : False :=
  absurd (s.arity_pos σ rfl) (by omega)

/-- The result of the one-step chase is a result of the chase of `{R(a, b)}` under `R[1] ⊆ R[1]`. -/
example : IsChaseResult {self₀} start {R a b, R a x} := Or.inl ⟨oneStep, rfl⟩

/-- A dependency of arity zero leaves no result of the chase. -/
example (σ : IND schema) (hσ : σ.arity = 0) (X : Set (Atom schema (Term schema Bool Empty))) :
    ¬ IsChaseResult {σ} start X := by
  rintro (⟨s, -⟩ | ⟨s, -⟩) <;> exact absurd (s.arity_pos σ rfl) (by omega)

/-- The infinite example from the library: no finite chase sequence, and an infinite result. -/
example : ¬ Nonempty (FiniteChaseSequence {ind} start) := not_nonempty_finiteChaseSequence

example : infiniteChaseSequence.result.Infinite := infinite_result

/-- The result of the infinite example is an infinite result of the chase. -/
example : IsChaseResult {ind} start infiniteChaseSequence.result :=
  Or.inr ⟨infiniteChaseSequence, rfl⟩

/-- Each transition of the growing chain remains legal when there is a second dependency. -/
example (i : ℕ) : Step {ind, self₀} (chain i) (chain (i + 1)) := by
  obtain ⟨σ, hσ, ū, happ, heq⟩ := infiniteChaseSequence.step i
  exact ⟨σ, Or.inl hσ, ū, happ, heq⟩

private theorem self₀_ne_ind : self₀ ≠ ind := by
  intro h
  have heq := congrArg (fun σ : IND schema => (0 : Fin 2) ∈ Set.range σ.lhs) h
  have hz : (0 : Fin 2) ∈ Set.range self₀.lhs := ⟨⟨0, Nat.one_pos⟩, rfl⟩
  obtain ⟨i, hi⟩ := heq.mp hz
  exact (by decide : (1 : Fin 2) ≠ 0) hi

/-- Every step can be legal while a dependency at a later stage is starved forever. -/
example : ¬ ∃ s : InfiniteChaseSequence {ind, self₀} start, s.sets = chain := by
  rintro ⟨s, hs⟩
  let t : schema.Attr self₀.source → Term schema Bool Empty := (atom 1).2
  have hmem : ⟨self₀.source, t⟩ ∈ s.sets 1 := hs ▸ atom_mem_chain le_rfl
  obtain ⟨j, -, hj⟩ := s.fair 1 self₀ (Or.inr rfl) t hmem
  rw [hs, newAtom_self₀ t] at hj
  obtain ⟨k, -, hk⟩ := hj
  have hh := congrFun (mk_eq_mk_iff.mp hk) (1 : Fin 2)
  cases k with
  | zero => exact nomatch hh
  | succ k => exact self₀_ne_ind (Term.fresh.inj hh).1

end Cslib.Databases.INDChase.Tests
