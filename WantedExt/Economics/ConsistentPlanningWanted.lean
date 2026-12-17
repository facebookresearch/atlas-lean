/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.Defs.Unbundled
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Bases

namespace WantedExt.Economics.ConsistentPlanningWanted

@[expose] public section

universe u

structure Information (Ω : Type u) (T : ℕ) where
  algebra : Set (Set Ω)
  univ_mem : Set.univ ∈ algebra
  compl_mem : ∀ C ∈ algebra, Cᶜ ∈ algebra
  union_mem : ∀ C ∈ algebra, ∀ D ∈ algebra, C ∪ D ∈ algebra
  partition : ℕ → Set (Set Ω)
  finite_partition : ∀ n ≤ T, (partition n).Finite
  nonempty_cells : ∀ n ≤ T, ∀ C ∈ partition n, C.Nonempty
  unique_cell : ∀ n ≤ T, ∀ ω : Ω, ∃! C, C ∈ partition n ∧ ω ∈ C
  measurable_cells : ∀ n ≤ T, ∀ C ∈ partition n, C ∈ algebra
  refines : ∀ n < T, ∀ D ∈ partition n, ∃ C ∈ partition (n + 1), D ⊆ C
  initial_partition : partition T = {Set.univ}

abbrev Branch {Ω : Type u} {T : ℕ} (I : Information Ω T) (n : ℕ) (C : Set Ω) :=
  {D : Set Ω // D ∈ I.partition n ∧ D ⊆ C}

@[reducible] def Tree {Ω : Type u} {T : ℕ} (I : Information Ω T) (X : Type u) :
    ℕ → Set Ω → Type u
  | 0, _ => X
  | n + 1, C => Set ((D : Branch I n C) → Tree I X n D.val)

abbrev Action {Ω X : Type u} {T : ℕ} (I : Information Ω T) (n : ℕ) (C : Set Ω) :=
  (D : Branch I n C) → Tree I X n D.val

def Admissible {Ω X : Type u} {T : ℕ} (I : Information Ω T) :
    (n : ℕ) → (C : Set Ω) → Tree I X n C → Prop
  | 0, _, _ => True
  | n + 1, C, f => f.Finite ∧ f.Nonempty ∧
      ∀ a ∈ f, ∀ D : Branch I n C, Admissible I n D.val (a D)

def Plan {Ω X : Type u} {T : ℕ} (I : Information Ω T) :
    (n : ℕ) → (C : Set Ω) → Tree I X n C → Prop
  | 0, _, _ => True
  | n + 1, C, f => (∃ a, f = {a}) ∧ ∀ a ∈ f, ∀ D : Branch I n C, Plan I n D.val (a D)

@[reducible] def Choice {Ω : Type u} {T : ℕ} (I : Information Ω T) (X : Type u) :
    ℕ → Set Ω → Type u
  | 0, _ => X
  | n + 1, C => Action (X := X) I n C

def committed {Ω X : Type u} {T : ℕ} (I : Information Ω T) :
    (n : ℕ) → (C : Set Ω) → Choice I X n C → Tree I X n C
  | 0, _, x => x
  | _ + 1, _, a => {a}

def available {Ω X : Type u} {T : ℕ} (I : Information Ω T) :
    (n : ℕ) → (C : Set Ω) → Tree I X n C → Set (Choice I X n C)
  | 0, _, x => {x}
  | _ + 1, _, f => f

inductive History {Ω : Type u} {T : ℕ} (I : Information Ω T) (X : Type u) :
    (n : ℕ) → (C : Set Ω) → Tree I X n C →
      (m : ℕ) → (D : Set Ω) → Tree I X m D → Type u
  | initial {n : ℕ} {C : Set Ω} (f : Tree I X n C) : History I X n C f n C f
  | step {n m : ℕ} {C E : Set Ω} {f : Tree I X (n + 1) C}
      (a : Action (X := X) I n C) (ha : a ∈ f) (D : Branch I n C)
      {g : Tree I X m E} (h : History I X n D.val (a D) m E g) :
      History I X (n + 1) C f m E g

noncomputable def compose {Ω X : Type u} {T : ℕ} {I : Information Ω T}
    {n m : ℕ} {C D : Set Ω} {f : Tree I X n C} {g : Tree I X m D}
    (h : History I X n C f m D g) (replacement : Tree I X m D) : Tree I X n C :=
  match h with
  | .initial _ => replacement
  | @History.step _ _ _ _ _ _ _ _ f a _ B _ h =>
      insert (@Function.update _ _ (Classical.decEq _) a B (compose h replacement)) (f \ {a})

structure CPS {Ω : Type u} {T : ℕ} (I : Information Ω T) (X : Type u) where
  weak : (n : ℕ) → (C : Set Ω) → Tree I X (n + 1) C → Tree I X (n + 1) C → Prop

def indifferent {α : Type u} (r : α → α → Prop) (f g : α) : Prop := r f g ∧ r g f

def strict {α : Type u} (r : α → α → Prop) (f g : α) : Prop := r f g ∧ ¬ r g f

def WeakOrderOn {α : Type u} (r : α → α → Prop) (s : Set α) : Prop :=
  Std.Total (fun f g : s => r f.val g.val) ∧ IsTrans s (fun f g : s => r f.val g.val)

def candidates {Ω X : Type u} {T : ℕ} (I : Information Ω T)
    (n : ℕ) (C : Set Ω) (f : Tree I X (n + 1) C)
    (continuations : (D : Branch I n C) → Tree I X n D.val → Set (Choice I X n D.val)) :
    Set (Action (X := X) I n C) :=
  {b | ∃ a ∈ f, ∀ D, ∃ c ∈ continuations D (a D), b D = committed I n D.val c}

def consistentPlanning {Ω X : Type u} {T : ℕ} (I : Information Ω T) (P : CPS I X) :
    (n : ℕ) → (C : Set Ω) → Tree I X n C → Set (Choice I X n C)
  | 0, _, x => {x}
  | n + 1, C, f =>
      let cp₀ := candidates I n C f (fun D g => consistentPlanning I P n D.val g)
      {b | b ∈ cp₀ ∧ ∀ a ∈ cp₀, P.weak n C {b} {a}}

def nextCommitment {Ω X : Type u} {T : ℕ} (I : Information Ω T)
    (n : ℕ) (C : Set Ω) (f : Tree I X (n + 1) C) : Tree I X (n + 1) C :=
  candidates I n C f (fun D g => available I n D.val g)

theorem nextCommitment_lastPeriod {Ω X : Type u} {T : ℕ} (I : Information Ω T)
    (C : Set Ω) (f : Tree I X 1 C) : nextCommitment I 0 C f = f := by
  ext b
  change (∃ a ∈ f, ∀ D, ∃ c ∈ ({a D} : Set X), b D = c) ↔ b ∈ f
  constructor
  · rintro ⟨a, ha, hb⟩
    have hba : b = a := by
      funext D
      obtain ⟨c, hc, hbc⟩ := hb D
      exact hbc.trans (Set.mem_singleton_iff.mp hc)
    exact hba.symm ▸ ha
  · intro hb
    exact ⟨b, hb, fun D => ⟨b D, Set.mem_singleton (b D), rfl⟩⟩

def Sophistication {Ω X : Type u} {T : ℕ} (I : Information Ω T) (P : CPS I X) : Prop :=
  ∀ n, n + 1 ≤ T → ∀ C ∈ I.partition (n + 1), ∀ f : Tree I X (n + 1) C,
    Admissible I (n + 1) C f →
    ∀ m D (k : Tree I X (m + 1) D) (h : History I X (n + 1) C f (m + 1) D k),
      m < n → ∀ g : Tree I X (m + 1) D, Admissible I (m + 1) D g → g ⊂ k →
        (∀ b ∈ g, ∀ w ∈ k \ g, strict (P.weak m D) {b} {w}) →
        indifferent (P.weak n C) f (compose h g)

def WeakCommitment {Ω X : Type u} {T : ℕ} (I : Information Ω T) (P : CPS I X) : Prop :=
  ∀ n, n + 1 ≤ T → ∀ C ∈ I.partition (n + 1), ∀ f : Tree I X (n + 1) C,
    Admissible I (n + 1) C f →
    ∀ m D (k : Tree I X (m + 2) D) (h : History I X (n + 1) C f (m + 2) D k),
      (∀ a ∈ k, ∀ E, ∀ b ∈ a E, ∀ c ∈ a E,
        indifferent (P.weak m E.val) {b} {c}) →
        indifferent (P.weak n C) f (compose h (nextCommitment I (m + 1) D k))

def StrategicRationality {Ω X : Type u} {T : ℕ} (I : Information Ω T) (P : CPS I X) : Prop :=
  ∀ n, n + 1 ≤ T → ∀ C ∈ I.partition (n + 1), ∀ f g : Tree I X (n + 1) C,
    Admissible I (n + 1) C f → Admissible I (n + 1) C g → f ⊆ g →
      (∀ b ∈ f, ∀ w ∈ g, P.weak n C {b} {w}) → indifferent (P.weak n C) f g

/-- **Behavioral characterization of consistent planning.** On a finite information tree
with a state-space algebra and a connected separable outcome space, suppose the conditional
preferences are weak orders on plans. They are weak orders on all trees and satisfy
Sophistication, Weak commitment, and Strategic rationality if and only if every tree is
indifferent to every singleton selected by consistent planning at its initial history.

Nodes are information cells, so conditional preferences agree within each cell. The index
`n` is the number of periods remaining; `I.partition n` is the partition at time `T - n`.
Actions are maps on the next-period cells contained in the current cell, expressing
next-partition measurability without extending actions outside their domains. Information
partitions have nonempty cells, and admissibility requires every nonterminal continuation
to be a nonempty finite action set. Consistent histories are cell paths with available
actions, and `compose` substitutes their continuation.
Terminal continuations are outcomes, committed outcomes are unchanged, and no preference
is imposed at the terminal period. Weak commitment is therefore stated where the
next-period preference exists; at the last decision period its replacement is the original
continuation. No nonemptiness of the consistent-planning set is assumed.

Source: M. Siniscalchi, "Dynamic choice under ambiguity", Theoretical Economics 6 (2011),
379–421, Sections 3.1–3.3 and 4.3, Definitions 1–3 and 5–6, Axioms 10–12, Theorem 2,
https://doi.org/10.3982/TE571. -/
theorem_wanted consistentPlanning_characterization
    {Ω X : Type u} {T : ℕ} [TopologicalSpace X] [ConnectedSpace X]
    [TopologicalSpace.SeparableSpace X]
    (I : Information Ω T) (P : CPS I X)
    (weakOrderOnPlans : ∀ n, n + 1 ≤ T → ∀ C ∈ I.partition (n + 1),
      WeakOrderOn (P.weak n C)
        {f | Admissible I (n + 1) C f ∧ Plan I (n + 1) C f}) :
    ((∀ n, n + 1 ≤ T → ∀ C ∈ I.partition (n + 1),
        WeakOrderOn (P.weak n C) {f | Admissible I (n + 1) C f}) ∧
      Sophistication I P ∧ WeakCommitment I P ∧ StrategicRationality I P) ↔
    (∀ n, n + 1 ≤ T → ∀ C ∈ I.partition (n + 1), ∀ f : Tree I X (n + 1) C,
      Admissible I (n + 1) C f → ∀ a ∈ consistentPlanning I P (n + 1) C f,
        indifferent (P.weak n C) f {a})

end

end WantedExt.Economics.ConsistentPlanningWanted
