/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Abel

/-!
# Groups of reversible moving-head Turing machines

A local rule reads and overwrites finite patterns relative to the old head, changes the
state, and moves the head. The alphabet and state space are finite for composition: the
first rule has finitely many possible displacements, so the composite can read and write
within the union of finitely many translated windows. The lattice of sites may be any
additive commutative group, in particular `Fin d → ℤ`.

Reversible machines are permutations whose forward and inverse maps are both local. Rules
are witnesses to locality, not part of a group element: two rules inducing the same
permutation describe the same machine. The subgroups preserving the head and preserving
the tape are local permutations and reversible finite-state automata, respectively.
The elementary machines form their join.

## References

* S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups,
  generators, and computability*, Forum of Mathematics, Sigma **13** (2025), e176,
  [doi:10.1017/fms.2025.10118](https://doi.org/10.1017/fms.2025.10118), §2.1,
  Definition 2.1 and Corollary 2.6, and Definitions 3.1, 3.3 and 3.9.
-/

public section

namespace Cslib.ReversibleTuringMachine

/-- A tape indexed by the sites `Γ`, a state, and the position of one moving head. -/
@[ext] structure Configuration (σ Q Γ : Type*) where
  /-- The symbol at each absolute tape position. -/
  tape : Γ → σ
  /-- The current state. -/
  state : Q
  /-- The absolute position of the head. -/
  head : Γ

variable {σ Q Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]

/-- The input pattern in a read window `R`, with each site measured from the current head. -/
@[expose] def Configuration.read (c : Configuration σ Q Γ) (R : Finset Γ) : R → σ :=
  fun i ↦ c.tape (c.head + i)

/-- A rule from a read pattern and state to an overwrite pattern, state and displacement.
Both windows use offsets measured from the old head, including the write window. -/
abbrev LocalRule (σ Q : Type*) {Γ : Type*} (R W : Finset Γ) :=
  ((R → σ) × Q) → (W → σ) × Q × Γ

/-- Apply a local rule, leaving all sites outside the translated write window unchanged. -/
@[expose] def LocalRule.step {R W : Finset Γ} (f : LocalRule σ Q R W)
    (c : Configuration σ Q Γ) : Configuration σ Q Γ :=
  let r := f (c.read R, c.state)
  ⟨fun i ↦ if h : i - c.head ∈ W then r.1 ⟨i - c.head, h⟩ else c.tape i,
    r.2.1, c.head + r.2.2⟩

/-- The configuration transformations represented by some pair of finite windows and a rule. -/
@[expose] def IsLocal (f : Configuration σ Q Γ → Configuration σ Q Γ) : Prop :=
  ∃ (R W : Finset Γ) (rule : LocalRule σ Q R W), f = rule.step

/-- Identity is local: it reads and writes the empty windows, without moving or changing state. -/
theorem isLocal_id : IsLocal (id : Configuration σ Q Γ → Configuration σ Q Γ) := by
  refine ⟨∅, ∅, fun input ↦ (fun i ↦ False.elim (Finset.notMem_empty _ i.2), input.2, 0), ?_⟩
  funext c
  apply Configuration.ext <;> simp [LocalRule.step]

section Composition

variable [Fintype σ] [Fintype Q] {R W R' W' : Finset Γ}

private def moves (f : LocalRule σ Q R W) : Finset Γ :=
  Finset.univ.image fun x ↦ (f x).2.2

omit [AddCommGroup Γ] in
private theorem mem_moves (f : LocalRule σ Q R W) (x : (R → σ) × Q) :
    (f x).2.2 ∈ moves f :=
  Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩

private def shifted (f : LocalRule σ Q R W) (S : Finset Γ) : Finset Γ :=
  (moves f).biUnion fun d ↦ S.image fun i ↦ d + i

private theorem mem_shifted (f : LocalRule σ Q R W) {S : Finset Γ} {d i : Γ}
    (hd : d ∈ moves f) (hi : i ∈ S) : d + i ∈ shifted f S :=
  Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩

private def combinedWrites (f : LocalRule σ Q R W) (W' : Finset Γ) : Finset Γ :=
  W ∪ shifted f W'

private def combinedReads (f : LocalRule σ Q R W) (R' W' : Finset Γ) : Finset Γ :=
  (R ∪ shifted f R') ∪ combinedWrites f W'

private def firstInput (f : LocalRule σ Q R W) (R' W' : Finset Γ)
    (input : (combinedReads f R' W' → σ) × Q) : (R → σ) × Q :=
  (fun i ↦ input.1 ⟨i, Finset.mem_union_left _ (Finset.mem_union_left _ i.2)⟩, input.2)

private def intermediate (f : LocalRule σ Q R W) (R' W' : Finset Γ)
    (input : (combinedReads f R' W' → σ) × Q) (i : combinedReads f R' W') : σ :=
  if hi : i.1 ∈ W then (f (firstInput f R' W' input)).1 ⟨i, hi⟩ else input.1 i

private def secondInput (f : LocalRule σ Q R W) (R' W' : Finset Γ)
    (input : (combinedReads f R' W' → σ) × Q) : (R' → σ) × Q :=
  let x := firstInput f R' W' input
  let d := (f x).2.2
  (fun i ↦ intermediate f R' W' input ⟨d + i,
    Finset.mem_union_left _ (Finset.mem_union_right _ (mem_shifted f (mem_moves f x) i.2))⟩,
    (f x).2.1)

private def compose (f : LocalRule σ Q R W) (g : LocalRule σ Q R' W') :
    LocalRule σ Q (combinedReads f R' W') (combinedWrites f W') := fun input ↦
  let x := f (firstInput f R' W' input)
  let y := g (secondInput f R' W' input)
  (fun i ↦ if hi : i.1 - x.2.2 ∈ W' then y.1 ⟨i.1 - x.2.2, hi⟩
    else intermediate f R' W' input ⟨i, Finset.mem_union_right _ i.2⟩,
    y.2.1, x.2.2 + y.2.2)

private theorem firstInput_read (f : LocalRule σ Q R W) (c : Configuration σ Q Γ) :
    firstInput f R' W' (c.read (combinedReads f R' W'), c.state) = (c.read R, c.state) :=
  rfl

private theorem secondInput_read (f : LocalRule σ Q R W) (c : Configuration σ Q Γ) :
    secondInput f R' W' (c.read (combinedReads f R' W'), c.state) =
      ((f.step c).read R', (f.step c).state) := by
  apply Prod.ext
  · funext i
    let d := (f (c.read R, c.state)).2.2
    by_cases hi : d + (i : Γ) ∈ W <;>
      simp [secondInput, intermediate, firstInput_read, Configuration.read, LocalRule.step,
        add_assoc, d, hi]
  · rfl

private theorem step_compose (f : LocalRule σ Q R W) (g : LocalRule σ Q R' W')
    (c : Configuration σ Q Γ) : (compose f g).step c = g.step (f.step c) := by
  let x := f (c.read R, c.state)
  apply Configuration.ext
  · funext i
    have hshift : i - (c.head + x.2.2) = i - c.head - x.2.2 := by abel
    dsimp only [x] at hshift
    have hd : x.2.2 ∈ moves f := mem_moves f _
    simp only [LocalRule.step, compose, firstInput_read, secondInput_read, intermediate]
    change (if h : i - c.head ∈ combinedWrites f W' then _ else c.tape i) = _
    have hback : c.head + (i - c.head) = i := by abel
    by_cases hw : i - c.head ∈ combinedWrites f W'
    · rw [dite_eq_left hw]
      simp only [hshift, Configuration.read, hback]
    · have hf : i - c.head ∉ W := fun hi ↦ hw (Finset.mem_union_left _ hi)
      have hg : i - c.head - x.2.2 ∉ W' := by
        intro hi
        have q := mem_shifted f hd hi
        have e : x.2.2 + (i - c.head - x.2.2) = i - c.head := by abel
        rw [e] at q
        exact hw (Finset.mem_union_right _ q)
      dsimp only [x] at hg
      simp only [dite_eq_right hw, hshift, dite_eq_right hg, dite_eq_right hf]
  · simp only [LocalRule.step, compose, secondInput_read]
  · simp only [LocalRule.step, compose, firstInput_read, secondInput_read, add_assoc]

end Composition

variable [Finite σ] [Finite Q]

/-- For a finite alphabet and finite state space, a composite of local transformations is
local. For the second window take the union of its translates by all displacements of the
first rule. Read the entire composite write window so that sites not actually overwritten
in a branch retain their old symbols. -/
theorem IsLocal.comp {f g : Configuration σ Q Γ → Configuration σ Q Γ}
    (hg : IsLocal g) (hf : IsLocal f) : IsLocal (g ∘ f) := by
  let _ := Fintype.ofFinite σ
  let _ := Fintype.ofFinite Q
  obtain ⟨R, W, f, rfl⟩ := hf
  obtain ⟨R', W', g, rfl⟩ := hg
  exact ⟨_, _, compose f g, funext fun c ↦ (step_compose f g c).symm⟩

/-- Reversible moving-head machines: permutations whose forward and inverse maps are both
realized by finite local rules. The two witnessing rules need not use the same windows. -/
@[expose] def reversibleMachines : Subgroup (Equiv.Perm (Configuration σ Q Γ)) where
  carrier := {e | IsLocal e ∧ IsLocal e.symm}
  one_mem' := ⟨isLocal_id, isLocal_id⟩
  mul_mem' hf hg := ⟨hf.1.comp hg.1, hg.2.comp hf.2⟩
  inv_mem' h := ⟨h.2, h.1⟩

/-- The local-permutation subgroup consists of reversible machines that never move the head. -/
@[expose] def localPermutations : Subgroup (reversibleMachines (σ := σ) (Q := Q) (Γ := Γ)) where
  carrier := {e | ∀ c, (e.1 c).head = c.head}
  one_mem' := fun _ ↦ rfl
  mul_mem' hf hg := fun c ↦ (hf _).trans (hg c)
  inv_mem' {e} he := fun c ↦ by
    change (e.1.symm c).head = c.head
    simpa only [Equiv.apply_symm_apply] using (he (e.1.symm c)).symm

/-- The reversible finite-state automata are machines that leave the entire tape unchanged. -/
@[expose] def finiteStateMachines : Subgroup (reversibleMachines (σ := σ) (Q := Q) (Γ := Γ)) where
  carrier := {e | ∀ c, (e.1 c).tape = c.tape}
  one_mem' := fun _ ↦ rfl
  mul_mem' hf hg := fun c ↦ (hf _).trans (hg c)
  inv_mem' {e} he := fun c ↦ by
    change (e.1.symm c).tape = c.tape
    simpa only [Equiv.apply_symm_apply] using (he (e.1.symm c)).symm

/-- The elementary machines are generated by local permutations and reversible finite-state
machines. This definition does not assert that every reversible machine is elementary. -/
@[expose] def elementaryMachines : Subgroup (reversibleMachines (σ := σ) (Q := Q) (Γ := Γ)) :=
  localPermutations ⊔ finiteStateMachines

/-- A classical moving-head machine on the line has a rule that reads and writes only at the
head and moves at most one site in a step. -/
@[expose] def IsClassical (f : Configuration σ Q ℤ → Configuration σ Q ℤ) : Prop :=
  ∃ rule : LocalRule σ Q ({0} : Finset ℤ) ({0} : Finset ℤ),
    f = rule.step ∧ ∀ x, -1 ≤ (rule x).2.2 ∧ (rule x).2.2 ≤ 1

end Cslib.ReversibleTuringMachine
