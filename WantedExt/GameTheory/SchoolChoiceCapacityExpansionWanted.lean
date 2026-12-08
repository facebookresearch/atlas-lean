/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace MathlibExt.GameTheory.SchoolChoiceCapacityExpansionWanted

open scoped BigOperators

structure SchoolChoiceInstance (S C : Type*) [Fintype S] [Fintype C] [DecidableEq C] where
  cap : C → ℕ
  schoolRank : C → S → ℕ
  schoolRank_inj : ∀ c, Function.Injective (schoolRank c)
  studRank : S → Option C → ℕ
  studRank_inj : ∀ s, Function.Injective (studRank s)
  penalty : S → ℕ

namespace SchoolChoiceInstance

def list {S C : Type*} [Fintype S] [Fintype C] [DecidableEq C]
    (Γ : SchoolChoiceInstance S C) (s : S) : Finset (Option C) :=
  Finset.univ.filter (fun o => Γ.studRank s o ≤ Γ.studRank s none)

def E {S C : Type*} [Fintype S] [Fintype C] [DecidableEq C]
    (Γ : SchoolChoiceInstance S C) : Finset (S × Option C) :=
  Finset.univ.filter (fun p => p.2 ∈ Γ.list p.1)

def position {S C : Type*} [Fintype S] [Fintype C] [DecidableEq C]
    (Γ : SchoolChoiceInstance S C) (s : S) (c : C) : ℕ :=
  ((Γ.list s).filter (fun o => Γ.studRank s o ≤ Γ.studRank s (some c))).card

def assigned {S C : Type*} [Fintype S] [Fintype C] [DecidableEq C]
    (μ : S → Option C) (c : C) : Finset S :=
  Finset.univ.filter (fun s => μ s = some c)

def IsMatching {S C : Type*} [Fintype S] [Fintype C] [DecidableEq C]
    (Γ : SchoolChoiceInstance S C) (μ : S → Option C) : Prop :=
  (∀ s, μ s ∈ Γ.list s) ∧ ∀ c, (assigned μ c).card ≤ Γ.cap c

def Blocks {S C : Type*} [Fintype S] [Fintype C] [DecidableEq C]
    (Γ : SchoolChoiceInstance S C) (μ : S → Option C) (s : S) (c : C) : Prop :=
  (s, some c) ∈ Γ.E ∧
    Γ.studRank s (some c) < Γ.studRank s (μ s) ∧
    ((assigned μ c).card < Γ.cap c ∨
      ∃ s', μ s' = some c ∧ Γ.schoolRank c s < Γ.schoolRank c s')

def Stable {S C : Type*} [Fintype S] [Fintype C] [DecidableEq C]
    (Γ : SchoolChoiceInstance S C) (μ : S → Option C) : Prop :=
  Γ.IsMatching μ ∧ ∀ s c, ¬ Γ.Blocks μ s c

def expand {S C : Type*} [Fintype S] [Fintype C] [DecidableEq C]
    (Γ : SchoolChoiceInstance S C) (t : C → ℕ) : SchoolChoiceInstance S C :=
  { Γ with cap := fun c => Γ.cap c + t c }

def objective {S C : Type*} [Fintype S] [Fintype C] [DecidableEq C]
    (Γ : SchoolChoiceInstance S C) (μ : S → Option C) : ℕ :=
  ∑ s, match μ s with
    | some c => Γ.position s c
    | none => Γ.penalty s

end SchoolChoiceInstance

open SchoolChoiceInstance

/-- **Capacity expansion in school choice.** A school-choice instance `Γ = ⟨S, C, ≻, q⟩`
has finite sets `S` of students and `C` of schools, capacities `q`, a strict order of each
school over students and a strict preference of each student over schools plus the outside
option `∅`, here encoded by injective rank functions with smaller ranks preferred. Each
school's rank function is total over `S`. Each student's list holds the schools
preferred to `∅` followed by `∅`; `E` pairs each student with its list entries. The rank of a
school on a list is its 1-based position counting list members, and each student carries a
given unassigned penalty. A matching assigns every student a list entry within capacities; a
pair blocks it when the student prefers the school and the school has room or prefers the
student to someone seated; a matching is stable when no pair blocks it. Given a budget `B` of
additional seats, the capacity expansion problem minimizes the sum of ranks over expansions
`t` and matchings `μ` with `∑ t ≤ B` and `μ` stable in `Γ_t`, where `Γ_t` adds `t` to the
capacities. The objective is the sum over students of `position s c` when `μ s = some c` and of
`penalty s` when `μ s = none`. The wanted data are the optimal pairs: an expansion within
budget together with a stable matching in the expanded instance, minimizing the objective over
all such pairs; expansion preserves preferences, so the objective is evaluated in `Γ`.

Sources: Federico Bobbio, Margarida Carvalho, Andrea Lodi, Ignacio Rios and Alfredo Torrico,
*Capacity planning in stable matching*, Operations Research (2026), Sections 3.1–3.2, the
school-choice model and Problem 1; read in the authors' accepted manuscript.
`https://doi.org/10.1287/opre.2023.0386` -/
def_wanted schoolChoiceCapacityExpansion {S C : Type*} [Fintype S] [Fintype C] [DecidableEq C]
    (Γ : SchoolChoiceInstance S C) (B : ℕ) :
    { p : (C → ℕ) × (S → Option C) //
      ∑ c, p.1 c ≤ B ∧
      (Γ.expand p.1).Stable p.2 ∧
      ∀ q : (C → ℕ) × (S → Option C),
        ∑ c, q.1 c ≤ B → (Γ.expand q.1).Stable q.2 → Γ.objective p.2 ≤ Γ.objective q.2 }

end MathlibExt.GameTheory.SchoolChoiceCapacityExpansionWanted
