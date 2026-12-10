/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.IntervalMinDEE
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! # Tests for interval MinDEE pruning for continuous rotamers

Two residue positions with rotamers `false` and `true` each, one real dihedral angle per position,
the modal angle `3/2`, and template energy `5`. In the system `S₁` every voxel is the interval
`[1, 2]`; in `S₃` the voxel of rotamer `true` at position `0` is `[1, 5/2]` (both are `Sys c` for a
bound `c ≥ 2` of that voxel). The energies are:

| energy | rotamer `false` | rotamer `true` |
|---|---|---|
| internal, position `0` | `-1/2` | `x` |
| internal, position `1` | `0` | `y` |
| pairwise, rotamer at position `0` | `0` | `-x` |

In `S₁`, rotamer `true` at position `0` has its least internal energy at `x = 1` and its least
pairwise energy at `x = 2`, so its lower bounds (`1` and `-2`) cannot be met at once: the lower
energies of `asg true false` and `asg true true` are `4` and `5`, their minimized energies `5`
and `6`. Rotamer `false` there is rigid in effect: `asg false false` and `asg false true` have
lower and minimized energies `9/2` and `11/2`. The minGMEC is `asg false false` (`9/2`), the least
lower bound is that of `asg true false` (`4`), and the interval is `I = 1/2`. The tests compute,
from the definitions:

* the lower bounds, lower energies, conformation energies and minimized energies of all four
  assignments, a conformation inside and one outside the voxels, and the interval;
* a conformation energy in `S₄`, the energies of `S₁` with the pairwise energy `x * y`, which
  reads the angles of both residues of the pair;
* the iMinDEE criterion at both positions: rotamer `false` at position `0`, which the minGMEC
  uses, meets it against `true` exactly when `I' < 1/2`, so pruning with `I' = 0` removes the
  minGMEC and pruning with `I' = I` does not; rotamers that meet it against themselves only;
* pruning and the surviving assignments at `-2` (none), `0`, `1/2` and `1`;
* the greedy estimation run: the guess `I₀ = 0` gives the best survivor `asg true false` and
  `I₁ = 1 > I₀`, and the second search at `I₁` finds the minGMEC;
* A\* searches that stop early, one that stops where the next lower bound equals the best energy,
  one over a list with tied lower bounds (in `S₃`), and lists that are out of order, miss a
  survivor, hold a pruned assignment, stop too early (also where the next minimized energy, but
  not the next lower bound, is above the best energy) or return the wrong assignment;
* the rigid energies at the modal angle, and a system with point voxels where the lower bounds
  are the rigid energies and Desmet's condition prunes rotamer `true` at position `0`;
* the Desmet condition on a table of rigid energies, in both directions. -/

@[expose] public section

open Domains.Biology.ComputationalBiology.IntervalMinDEE Finset

namespace DomainsTest.Biology.ComputationalBiology.IntervalMinDEE

/-- The maximum over the two rotamers `false` and `true`. -/
theorem sup'_bool (f : Bool → ℝ) : univ.sup' univ_nonempty f = max (f false) (f true) := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun b _ => by cases b <;> simp
  · exact max_le (le_sup' f (mem_univ _)) (le_sup' f (mem_univ _))

/-- The minimum over the two rotamers `false` and `true`. -/
theorem inf'_bool (f : Bool → ℝ) : univ.inf' univ_nonempty f = min (f false) (f true) := by
  apply le_antisymm
  · exact le_min (inf'_le f (mem_univ _)) (inf'_le f (mem_univ _))
  · exact Finset.le_inf' _ _ fun b _ => by cases b <;> simp

theorem erase_zero : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
theorem erase_one : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
theorem Ioi_zero : Ioi (0 : Fin 2) = {1} := by decide
theorem Ioi_one : Ioi (1 : Fin 2) = ∅ := by decide

/-- Infimum of an image attained at a point. -/
theorem sInf_image_eq {α : Type*} {s : Set α} {f : α → ℝ} {x : α} (hx : x ∈ s)
    (h : ∀ y ∈ s, f x ≤ f y) : sInf (f '' s) = f x :=
  IsLeast.csInf_eq ⟨Set.mem_image_of_mem f hx, by
    rintro _ ⟨y, hy, rfl⟩
    exact h y hy⟩

/-- Infimum of a binary image attained at a pair. -/
theorem sInf_image2_eq {α β : Type*} {s : Set α} {t : Set β} {f : α → β → ℝ} {x : α} {y : β}
    (hx : x ∈ s) (hy : y ∈ t) (h : ∀ x' ∈ s, ∀ y' ∈ t, f x y ≤ f x' y') :
    sInf (Set.image2 f s t) = f x y :=
  IsLeast.csInf_eq ⟨Set.mem_image2_of_mem hx hy, by
    rintro _ ⟨x', hx', y', hy', rfl⟩
    exact h x' hx' y' hy'⟩

/-! ### Desmet condition on rigid tables -/

/-- Rigid internal energies: at position `0`, `2` for rotamer `false` and `0` for `true`; at
position `1`, `3` and `0`. -/
def E₁ : ∀ _ : Fin 2, Bool → ℝ := fun i r =>
  if i = 0 then (if r then 0 else 2) else (if r then 0 else 3)

/-- Rigid pairwise energies at two different positions: `1` and `2` for rotamer `true` against
`true` and `false`, and `0` and `4` for rotamer `false`; on the unused diagonal, `100` against
rotamer `true` and `10` against `false`. -/
def E₂ : ∀ _ : Fin 2, Bool → ∀ _ : Fin 2, Bool → ℝ := fun i r j s =>
  if i = j then (if s then 100 else 10)
  else (if r then (if s then 1 else 2) else (if s then 0 else 4))

-- At position `1`, `0 + max (1, 2) = 2 < 3 + min (0, 4) = 3`.
example : desmetCriterion E₁ E₂ 1 false true := by
  simp only [desmetCriterion, erase_one, sum_singleton, sup'_bool, inf'_bool, E₁, E₂]
  norm_num

-- At position `0` the two sides are equal, `0 + max (1, 2) = 2 + min (0, 4) = 2`.
example : ¬ desmetCriterion E₁ E₂ 0 false true := by
  simp only [desmetCriterion, erase_zero, sum_singleton, sup'_bool, inf'_bool, E₁, E₂]
  norm_num

-- At position `1`, `3 + max (0, 4) = 7` is not below `0 + min (1, 2) = 1`.
example : ¬ desmetCriterion E₁ E₂ 1 true false := by
  simp only [desmetCriterion, erase_one, sum_singleton, sup'_bool, inf'_bool, E₁, E₂]
  norm_num

/-! ### A continuous-rotamer system with two positions -/

/-- Rotamers: `false` and `true` at both positions. -/
abbrev R2 : Fin 2 → Type := fun _ => Bool

/-- Side-chain dihedrals: one real angle at each position. -/
abbrev D2 : Fin 2 → Type := fun _ => ℝ

/-- Internal energies: `-1/2` for rotamer `false` at position `0` and `x` for rotamer `true`
there; `0` for rotamer `false` at position `1` and `x` for rotamer `true` there. -/
noncomputable def internal (i : Fin 2) (r : Bool) (x : ℝ) : ℝ :=
  if i = 0 then (if r then x else -1 / 2) else (if r then x else 0)

/-- Pairwise energy of rotamer `r` at position `0` with dihedral `x`: `-x` for `true`, `0` for
`false`, whatever position `1` does. -/
noncomputable def pairP (r : Bool) (x : ℝ) : ℝ := if r then -x else 0

/-- The symmetric pairwise energy built from `pairP`, with the values `3` for equal and `7` for
different rotamers on the diagonal `i = j`, which no energy uses. -/
noncomputable def pair (i : Fin 2) (r : Bool) (j : Fin 2) (s : Bool) (x y : ℝ) : ℝ :=
  if i = 0 ∧ j = 1 then pairP r x else if i = 1 ∧ j = 0 then pairP s y
  else if r = s then 3 else 7

/-- The test systems: template energy `5`, modal angle `3/2`, and voxels `[1, 2]` except
`[1, c]` for rotamer `true` at position `0`. -/
noncomputable def Sys (c : ℝ) (hc : 2 ≤ c) : ContinuousRotamerSystem R2 D2 where
  voxel i r := Set.Icc 1 (if i = 0 ∧ r = true then c else 2)
  modal _ _ := 3 / 2
  modal_mem_voxel i r := ⟨by norm_num, by split_ifs <;> linarith⟩
  templateEnergy := 5
  internalEnergy := internal
  pairEnergy := pair
  pairEnergy_comm i r j s x y := by
    unfold pair
    fin_cases i <;> fin_cases j <;> simp [eq_comm]
  bddBelow_internalEnergy i r := ⟨-1, by
    rintro _ ⟨x, hx, rfl⟩
    have := hx.1
    unfold internal
    split_ifs <;> linarith⟩
  bddBelow_pairEnergy i r j s := ⟨-c, by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have h1 := hx.2
    have h2 := hy.2
    unfold pair pairP
    split_ifs at h1 h2 ⊢ <;> linarith⟩

/-- The system with voxel `[1, 2]` for every rotamer. -/
noncomputable abbrev S₁ : ContinuousRotamerSystem R2 D2 := Sys 2 le_rfl

/-- The system with the wider voxel `[1, 5/2]` for rotamer `true` at position `0`. -/
noncomputable abbrev S₃ : ContinuousRotamerSystem R2 D2 := Sys (5 / 2) (by norm_num)

/-- The assignment with rotamer `u` at position `0` and `v` at position `1`. -/
def asg (u v : Bool) : Assignment R2 := ![u, v]

theorem mem_voxel {x c : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ c) : x ∈ Set.Icc (1 : ℝ) c := ⟨h1, h2⟩

section Family

variable {c : ℝ} {hc : 2 ≤ c}

theorem selfLower_zero_false : (Sys c hc).selfLower 0 false = -1 / 2 := by
  change sInf (internal 0 false '' Set.Icc 1 2) = _
  rw [sInf_image_eq (mem_voxel le_rfl one_le_two) (fun y _ => by simp [internal])]
  simp [internal]

theorem selfLower_zero_true : (Sys c hc).selfLower 0 true = 1 := by
  change sInf (internal 0 true '' Set.Icc 1 c) = _
  rw [sInf_image_eq (mem_voxel le_rfl (by linarith)) (fun y hy => by
    simpa [internal] using hy.1)]
  simp [internal]

theorem selfLower_one (s : Bool) : (Sys c hc).selfLower 1 s = if s then 1 else 0 := by
  change sInf (internal 1 s '' Set.Icc 1 2) = _
  rw [sInf_image_eq (mem_voxel le_rfl one_le_two) (fun y hy => by
    cases s <;> simp [internal, hy.1])]
  simp [internal]

theorem pairLower_false (s : Bool) : (Sys c hc).pairLower 0 false 1 s = 0 := by
  change sInf (Set.image2 (pair 0 false 1 s) (Set.Icc 1 2) (Set.Icc 1 2)) = _
  rw [sInf_image2_eq (mem_voxel le_rfl one_le_two) (mem_voxel le_rfl one_le_two)
    (fun _ _ _ _ => by simp [pair, pairP])]
  simp [pair, pairP]

theorem pairLower_true (s : Bool) : (Sys c hc).pairLower 0 true 1 s = -c := by
  change sInf (Set.image2 (pair 0 true 1 s) (Set.Icc 1 c) (Set.Icc 1 2)) = _
  rw [sInf_image2_eq (mem_voxel (by linarith) le_rfl) (mem_voxel le_rfl one_le_two)
    (fun x hx _ _ => by simpa [pair, pairP] using hx.2)]
  simp [pair, pairP]

theorem pairLower_one (r s : Bool) :
    (Sys c hc).pairLower 1 s 0 r = if r then -c else 0 := by
  cases r
  · change sInf (Set.image2 (pair 1 s 0 false) (Set.Icc 1 2) (Set.Icc 1 2)) = _
    rw [sInf_image2_eq (mem_voxel le_rfl one_le_two) (mem_voxel le_rfl one_le_two)
      (fun _ _ _ _ => by simp [pair, pairP])]
    simp [pair, pairP]
  · change sInf (Set.image2 (pair 1 s 0 true) (Set.Icc 1 2) (Set.Icc 1 c)) = _
    rw [sInf_image2_eq (mem_voxel le_rfl one_le_two) (mem_voxel (by linarith) le_rfl)
      (fun _ _ y hy => by simpa [pair, pairP] using hy.2)]
    simp [pair, pairP]

theorem templateEnergy_Sys : (Sys c hc).templateEnergy = 5 := rfl

-- Lower energy bounds `E⁻(asg u v)`; for `S₁` they are `4`, `5`, `9/2` and `11/2`.
theorem lowerEnergy_asg (u v : Bool) :
    (Sys c hc).lowerEnergy (asg u v) =
      5 + (if u then 1 else -1 / 2) + (if v then 1 else 0) + (if u then -c else 0) := by
  simp only [ContinuousRotamerSystem.lowerEnergy, Fin.sum_univ_two, Ioi_zero, Ioi_one,
    sum_singleton, sum_empty, templateEnergy_Sys, asg, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases u <;> cases v <;>
    simp [selfLower_zero_false, selfLower_zero_true, selfLower_one, pairLower_false,
      pairLower_true] <;> ring

theorem conformationEnergy_asg (u v : Bool) (χ : ∀ i, D2 i) :
    (Sys c hc).conformationEnergy (asg u v) χ =
      5 + (if u then 0 else -1 / 2) + (if v then χ 1 else 0) := by
  cases u <;> cases v <;>
    simp [ContinuousRotamerSystem.conformationEnergy, Sys, Fin.sum_univ_two, Ioi_one, asg,
      internal, pair, pairP] <;> ring

theorem one_mem_conformations (a : Assignment R2) :
    (fun _ => (1 : ℝ)) ∈ (Sys c hc).conformations a := by
  intro i _
  exact mem_voxel le_rfl (by split_ifs <;> linarith)

-- Minimized energies `E(asg u v)`: `5`, `6`, `9/2` and `11/2`.
theorem energy_asg (u v : Bool) :
    (Sys c hc).energy (asg u v) = 5 + (if u then 0 else -1 / 2) + (if v then 1 else 0) := by
  unfold ContinuousRotamerSystem.energy
  rw [sInf_image_eq (one_mem_conformations _) (fun y hy => by
    rw [conformationEnergy_asg, conformationEnergy_asg]
    have : (1 : ℝ) ≤ y 1 := (hy 1 (Set.mem_univ 1)).1
    cases v <;> simp [this])]
  rw [conformationEnergy_asg]

theorem criterion_zero (r t : Bool) (I' : ℝ) :
    (Sys c hc).IMinDEECriterion 0 r t I' ↔
      (if t then 1 - c else -1 / 2 : ℝ) < (if r then 1 - c else -1 / 2) - I' := by
  simp only [ContinuousRotamerSystem.IMinDEECriterion, erase_zero, sum_singleton, sup'_bool,
    inf'_bool]
  cases r <;> cases t <;>
    norm_num [selfLower_zero_false, selfLower_zero_true, pairLower_false, pairLower_true] <;>
    constructor <;> intro h <;> linarith

theorem criterion_one (r t : Bool) (I' : ℝ) :
    (Sys c hc).IMinDEECriterion 1 r t I' ↔
      (if t then 1 else 0 : ℝ) < (if r then 1 else 0) - c - I' := by
  have : -c ≤ 0 := by linarith
  simp only [ContinuousRotamerSystem.IMinDEECriterion, erase_one, sum_singleton, sup'_bool,
    inf'_bool, pairLower_one, selfLower_one]
  cases r <;> cases t <;> norm_num [max_eq_left this, min_eq_right this] <;>
    constructor <;> intro h <;> linarith

theorem isPruned_iff (I' : ℝ) (i : Fin 2) (r : Bool) :
    (Sys c hc).IsPruned I' i r ↔ (Sys c hc).IMinDEECriterion i r (!r) I' := by
  constructor
  · rintro ⟨t, ht, h⟩
    cases r <;> cases t <;> simp_all
  · intro h
    exact ⟨!r, by cases r <;> simp, h⟩

theorem mem_survivors_iff (I' : ℝ) (u v : Bool) :
    asg u v ∈ (Sys c hc).survivors I' ↔
      ¬ (Sys c hc).IsPruned I' 0 u ∧ ¬ (Sys c hc).IsPruned I' 1 v := by
  simp only [ContinuousRotamerSystem.survivors, Set.mem_ofPred_eq, Fin.forall_fin_two, asg,
    Matrix.cons_val_zero, Matrix.cons_val_one]

end Family

-- The lower bound is strictly below the minimized energy when rotamer `true` sits at
-- position `0`: its internal energy is least at angle `1` and its pairwise energy at angle `2`.
example : S₁.lowerEnergy (asg true false) = 4 := by norm_num [lowerEnergy_asg]
example : S₁.energy (asg true false) = 5 := by norm_num [energy_asg]
example : S₁.lowerEnergy (asg false false) = 9 / 2 := by norm_num [lowerEnergy_asg]
example : S₁.energy (asg false false) = 9 / 2 := by norm_num [energy_asg]
example : S₁.lowerEnergy (asg false true) = 11 / 2 := by norm_num [lowerEnergy_asg]
example : S₁.energy (asg true true) = 6 := by norm_num [energy_asg]

-- A conformation inside the voxels, one outside, and the energy of a conformation.
example : (fun _ => (3 / 2 : ℝ)) ∈ S₁.conformations (asg true false) := fun _ _ =>
  mem_voxel (by norm_num) (by norm_num)
example : (fun _ => (0 : ℝ)) ∉ S₁.conformations (asg true false) := fun h => by
  have := (h 0 (Set.mem_univ 0)).1
  norm_num at this
example : S₁.conformationEnergy (asg true true) (fun _ => 2) = 7 := by
  norm_num [conformationEnergy_asg]

/-- The energies of `S₁` with the pairwise energy `x * y` of the angles `x` and `y` at two
different positions, so that a conformation energy reads the angles of both residues of a pair
(the pairwise energy of `S₁` reads only the angle at position `0`). -/
noncomputable def S₄ : ContinuousRotamerSystem R2 D2 :=
  { S₁ with
    pairEnergy := fun i _ j _ x y => if i = j then 0 else x * y
    pairEnergy_comm := fun i _ j _ x y => by
      by_cases h : i = j
      · subst h
        simp
      · simp [h, Ne.symm h, mul_comm]
    bddBelow_pairEnergy := fun _ _ _ _ => ⟨0, by
      rintro _ ⟨x, ⟨hx, -⟩, y, ⟨hy, -⟩, rfl⟩
      dsimp only
      split_ifs <;> nlinarith⟩ }

-- The pairwise term reads the angles of both residues: `5 - 1/2 + 0 + 1 * 2 = 13/2`.
example : S₄.conformationEnergy (asg false false) ![1, 2] = 13 / 2 := by
  norm_num [ContinuousRotamerSystem.conformationEnergy, S₄, Sys, Fin.sum_univ_two, Ioi_one, asg,
    internal]

theorem eq_asg (a : Assignment R2) : a = asg (a 0) (a 1) := by
  funext i
  fin_cases i <;> rfl

-- The minGMEC is `asg false false`, and `asg true false` has the least lower bound.
theorem isMinOn_energy : IsMinOn S₁.energy Set.univ (asg false false) := by
  refine isMinOn_univ_iff.mpr fun a => ?_
  rw [eq_asg a]
  cases a 0 <;> cases a 1 <;> norm_num [energy_asg]

theorem isMinOn_lowerEnergy : IsMinOn S₁.lowerEnergy Set.univ (asg true false) := by
  refine isMinOn_univ_iff.mpr fun a => ?_
  rw [eq_asg a]
  cases a 0 <;> cases a 1 <;> norm_num [lowerEnergy_asg]

-- The interval `I = E(g) - E⁻(a*) = 9/2 - 4 = 1/2`.
example : S₁.interval (asg false false) (asg true false) = 1 / 2 := by
  norm_num [ContinuousRotamerSystem.interval, energy_asg, lowerEnergy_asg]

/-! ### The iMinDEE criterion and pruning -/

-- Rotamer `false` at position `0`, used by the minGMEC, meets the criterion against `true`
-- exactly when `I' < 1/2 = I`.
example : S₁.IMinDEECriterion 0 false true 0 := by norm_num [criterion_zero]
example : S₁.IMinDEECriterion 0 false true (2 / 5) := by norm_num [criterion_zero]
example : ¬ S₁.IMinDEECriterion 0 false true (1 / 2) := by norm_num [criterion_zero]
example : ¬ S₁.IMinDEECriterion 0 false true 1 := by norm_num [criterion_zero]
example : ¬ S₁.IMinDEECriterion 0 true false 0 := by norm_num [criterion_zero]
example : S₁.IMinDEECriterion 0 true false (-1) := by norm_num [criterion_zero]
-- At position `1` the maximum and minimum over the rotamers at position `0` differ.
example : S₁.IMinDEECriterion 1 true false (-3 / 2) := by norm_num [criterion_one]
example : ¬ S₁.IMinDEECriterion 1 true false (-1) := by norm_num [criterion_one]
example : ¬ S₁.IMinDEECriterion 1 false true (-3) := by norm_num [criterion_one]
-- With a negative `I'` a rotamer can meet the criterion against itself.
example : S₁.IMinDEECriterion 1 false false (-5 / 2) := by norm_num [criterion_one]

example : S₁.IsPruned 0 0 false := by
  rw [isPruned_iff]
  norm_num [criterion_zero]
example : ¬ S₁.IsPruned (1 / 2) 0 false := by
  rw [isPruned_iff]
  norm_num [criterion_zero]
example : ¬ S₁.IsPruned 0 0 true := by
  rw [isPruned_iff]
  norm_num [criterion_zero]
-- `false` at position `1` meets the criterion against itself at `-5/2` but is not pruned there.
example : ¬ S₁.IsPruned (-5 / 2) 1 false := by
  rw [isPruned_iff]
  norm_num [criterion_one]
example : S₁.IsPruned (-7 / 2) 1 false := by
  rw [isPruned_iff]
  norm_num [criterion_one]

-- With the guess `0`, the minGMEC `asg false false` is pruned; at `1/2` nothing is.
theorem mem_survivors_zero (a : Assignment R2) : a ∈ S₁.survivors 0 ↔ a 0 = true := by
  rw [eq_asg a, mem_survivors_iff, isPruned_iff, isPruned_iff]
  cases a 0 <;> cases a 1 <;> norm_num [criterion_zero, criterion_one, asg]

theorem mem_survivors_one (a : Assignment R2) : a ∈ S₁.survivors 1 := by
  rw [eq_asg a, mem_survivors_iff, isPruned_iff, isPruned_iff]
  cases a 0 <;> cases a 1 <;> norm_num [criterion_zero, criterion_one]

example : asg false false ∉ S₁.survivors 0 := by simp [mem_survivors_zero, asg]
example : asg false false ∈ S₁.survivors (1 / 2) := by
  rw [mem_survivors_iff, isPruned_iff, isPruned_iff]
  norm_num [criterion_zero, criterion_one]
-- At `-2` every rotamer at position `0` is pruned, so no assignment survives.
example : asg true true ∉ S₁.survivors (-2) := by
  rw [mem_survivors_iff, isPruned_iff, isPruned_iff]
  norm_num [criterion_zero, criterion_one]
example : asg false false ∉ S₁.survivors (-2) := by
  rw [mem_survivors_iff, isPruned_iff, isPruned_iff]
  norm_num [criterion_zero, criterion_one]

/-! ### Greedy estimation of minimization -/

-- First search with the guess `I₀ = 0`: the best survivor is `asg true false`, with
-- `I₁ = E(b) - E⁻(a*) = 5 - 4 = 1 > 0`, so the guess was too small.
example : IsMinOn S₁.energy (S₁.survivors 0) (asg true false) := by
  refine isMinOn_iff.mpr fun a ha => ?_
  rw [mem_survivors_zero] at ha
  rw [eq_asg a, ha]
  cases a 1 <;> norm_num [energy_asg]
example : S₁.interval (asg true false) (asg true false) = 1 := by
  norm_num [ContinuousRotamerSystem.interval, energy_asg, lowerEnergy_asg]
-- Second search with `I₁ = 1`: every assignment survives and the best is the minGMEC.
example : IsMinOn S₁.energy (S₁.survivors 1) (asg false false) :=
  isMinOn_iff.mpr fun a _ => isMinOn_univ_iff.mp isMinOn_energy a
-- With the guess `I₀ = 1/2` the best survivor is the minGMEC, and `I₁ = 1/2 ≤ I₀`.
example : S₁.interval (asg false false) (asg true false) ≤ 1 / 2 := by
  norm_num [ContinuousRotamerSystem.interval, energy_asg, lowerEnergy_asg]


/-! ### A* searches -/

/-- All four assignments in nondecreasing order of `E⁻` (`4`, `9/2`, `5`, `11/2`). -/
def l₁ : List (Assignment R2) := [asg true false, asg false false, asg true true, asg false true]

theorem mem_l₁ (a : Assignment R2) : a ∈ l₁ := by
  rw [eq_asg a]
  cases a 0 <;> cases a 1 <;> simp [l₁]

-- At `I' = 1` the search minimizes `asg true false` (`5`) and `asg false false` (`9/2`) and stops,
-- since the next lower bound, `5`, is at least `9/2`.
example : S₁.IsAStarSearch 1 l₁ 2 (asg false false) where
  mem_iff a := ⟨fun _ => mem_survivors_one a, fun _ => mem_l₁ a⟩
  pairwise_le := by norm_num [l₁, lowerEnergy_asg]
  mem_take := by simp [l₁]
  energy_le c hc := by
    simp only [l₁, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl <;> norm_num [energy_asg]
  stop _ := by norm_num [l₁, energy_asg, lowerEnergy_asg]

-- It cannot stop after one entry: the best energy `5` exceeds the next lower bound `9/2`.
example : ¬ S₁.IsAStarSearch 1 l₁ 1 (asg true false) := fun h => by
  have := h.stop (by simp [l₁])
  norm_num [l₁, energy_asg, lowerEnergy_asg] at this

-- The returned assignment must be among the entries the search minimized.
example : ¬ S₁.IsAStarSearch 1 l₁ 1 (asg false false) := fun h => by
  have := h.mem_take
  simp [l₁, asg] at this

-- After two entries the returned assignment must be the better of the two.
example : ¬ S₁.IsAStarSearch 1 l₁ 2 (asg true false) := fun h => by
  have := h.energy_le (asg false false) (by simp [l₁])
  norm_num [energy_asg] at this

-- A list out of order of `E⁻` is no search.
example : ¬ S₁.IsAStarSearch 1 [asg false false, asg true false, asg true true, asg false true] 4
    (asg false false) := fun h => by
  have := h.pairwise_le
  norm_num [lowerEnergy_asg] at this

-- A list that misses a surviving assignment is no search.
example : ¬ S₁.IsAStarSearch 1 [asg true false, asg false false, asg true true] 3
    (asg false false) := fun h => by
  have := (h.mem_iff (asg false true)).mpr (mem_survivors_one _)
  simp [asg] at this

-- At `I' = 0` only the assignments with `true` at position `0` survive; the search may stop
-- after `asg true false`, since the next lower bound, `5`, equals its energy.
example : S₁.IsAStarSearch 0 [asg true false, asg true true] 1 (asg true false) where
  mem_iff a := by
    rw [mem_survivors_zero, eq_asg a]
    cases a 0 <;> cases a 1 <;> simp [asg]
  pairwise_le := by norm_num [lowerEnergy_asg]
  mem_take := by simp
  energy_le c hc := by
    simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rw [hc]
  stop _ := by norm_num [energy_asg, lowerEnergy_asg]

-- A list that holds a pruned assignment is no search.
example : ¬ S₁.IsAStarSearch 0 [asg true false, asg false false, asg true true] 3
    (asg false false) := fun h => by
  have := (h.mem_iff (asg false false)).mp (by simp)
  simp [mem_survivors_zero, asg] at this

-- In `S₃` the lower bounds are `7/2`, `9/2`, `9/2` and `11/2` and the minimized energies `5`, `6`,
-- `9/2` and `11/2`; with `I' = 10` nothing is pruned.
theorem mem_survivors_ten (a : Assignment R2) : a ∈ S₃.survivors 10 := by
  rw [eq_asg a, mem_survivors_iff, isPruned_iff, isPruned_iff]
  cases a 0 <;> cases a 1 <;> norm_num [criterion_zero, criterion_one]

/-- All four assignments of `S₃` in nondecreasing order of `E⁻`, with a tie. -/
def l₃ : List (Assignment R2) := [asg true false, asg true true, asg false false, asg false true]

-- A search over a list with tied lower bounds, stopping after three entries.
example : S₃.IsAStarSearch 10 l₃ 3 (asg false false) where
  mem_iff a := ⟨fun _ => mem_survivors_ten a, fun _ => by
    rw [eq_asg a]
    cases a 0 <;> cases a 1 <;> simp [l₃]⟩
  pairwise_le := by norm_num [l₃, lowerEnergy_asg]
  mem_take := by simp [l₃]
  energy_le c hc := by
    simp only [l₃, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl | rfl <;> norm_num [energy_asg]
  stop _ := by norm_num [l₃, energy_asg, lowerEnergy_asg]

-- The stopping test uses the next lower bound (`9/2`), not the next minimized energy (`6`).
example : ¬ S₃.IsAStarSearch 10 l₃ 1 (asg true false) := fun h => by
  have := h.stop (by simp [l₃])
  norm_num [l₃, energy_asg, lowerEnergy_asg] at this

/-! ### Rigid rotamers -/

-- The rigid energies are those at the modal angle `3/2`.
example : S₁.rigidSelf 0 true = 3 / 2 := by
  norm_num [ContinuousRotamerSystem.rigidSelf, Sys, internal]
example : S₁.rigidSelf 0 false = -1 / 2 := by
  norm_num [ContinuousRotamerSystem.rigidSelf, Sys, internal]
example : S₁.rigidSelf 1 true = 3 / 2 := by
  norm_num [ContinuousRotamerSystem.rigidSelf, Sys, internal]
example : S₁.rigidPair 0 true 1 false = -3 / 2 := by
  norm_num [ContinuousRotamerSystem.rigidPair, Sys, pair, pairP]
example : S₁.rigidPair 1 false 0 true = -3 / 2 := by
  norm_num [ContinuousRotamerSystem.rigidPair, Sys, pair, pairP]
example : S₁.rigidPair 0 false 1 true = 0 := by
  norm_num [ContinuousRotamerSystem.rigidPair, Sys, pair, pairP]
-- The rigid energy of `asg true true` is `13/2`, above its minimized energy `6`.
example : S₁.rigidEnergy (asg true true) = 13 / 2 := by
  norm_num [ContinuousRotamerSystem.rigidEnergy, ContinuousRotamerSystem.rigidSelf,
    ContinuousRotamerSystem.rigidPair, Sys, Fin.sum_univ_two, Ioi_one, asg, internal, pair, pairP]

/-- The same energies with every voxel the single point `3/2`. -/
noncomputable def S₂ : ContinuousRotamerSystem R2 D2 :=
  { S₁ with
    voxel := fun _ _ => {3 / 2}
    modal_mem_voxel := fun _ _ => rfl
    bddBelow_internalEnergy := fun _ _ => by simp
    bddBelow_pairEnergy := fun _ _ _ _ => by simp }

example : S₂.selfLower 0 true = 3 / 2 := by
  change sInf (internal 0 true '' {3 / 2}) = _
  simp [internal]
example : S₂.pairLower 0 true 1 false = -3 / 2 := by
  change sInf (Set.image2 (pair 0 true 1 false) {3 / 2} {3 / 2}) = _
  norm_num [pair, pairP]
example : S₂.energy (asg true true) = 13 / 2 := by
  change sInf (S₂.conformationEnergy (asg true true) '' Set.univ.pi fun _ => {3 / 2}) = _
  rw [Set.univ_pi_singleton, Set.image_singleton, csInf_singleton]
  norm_num [ContinuousRotamerSystem.conformationEnergy, S₂, Sys, Fin.sum_univ_two, Ioi_one, asg,
    internal, pair, pairP]

-- With point voxels, Desmet's condition prunes rotamer `true` at position `0` against `false`,
-- and not the other way round.
example : desmetCriterion S₂.rigidSelf S₂.rigidPair 0 true false := by
  simp only [desmetCriterion, erase_zero, sum_singleton, sup'_bool, inf'_bool]
  norm_num [ContinuousRotamerSystem.rigidSelf, ContinuousRotamerSystem.rigidPair, S₂, Sys,
    internal, pair, pairP]
example : ¬ desmetCriterion S₂.rigidSelf S₂.rigidPair 0 false true := by
  simp only [desmetCriterion, erase_zero, sum_singleton, sup'_bool, inf'_bool]
  norm_num [ContinuousRotamerSystem.rigidSelf, ContinuousRotamerSystem.rigidPair, S₂, Sys,
    internal, pair, pairP]

end DomainsTest.Biology.ComputationalBiology.IntervalMinDEE
