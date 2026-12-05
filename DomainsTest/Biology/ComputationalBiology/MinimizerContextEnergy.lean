/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.MinimizerContextEnergy
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the context energy of random minimizers

Most fixtures use the alphabet `Fin 2`, window size `w = 2` and `k = 1`, so that a window has
`2` characters, a context has `3` characters and `w + 1 = 3` `1`-mers, and the baseline energy is
`2 / 3`. Counting tests use the computable schemes `f0` (always the first `k`-mer) and `fL` (the
leftmost `1`), and a scheme `fN` with `w = 3` that is not forward.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.MinimizerContextEnergy

open Finset Filter Topology
open scoped BigOperators
open Domains.Biology.ComputationalBiology.ModMinimizer
open Domains.Biology.ComputationalBiology.ForwardSchemeDensity
open Domains.Biology.ComputationalBiology.RandomMinimizerDensity
open Domains.Biology.ComputationalBiology.MinimizerContextEnergy

/-- Decidability of `Charged` for the computable test schemes. -/
instance instDecidableCharged {α : Type*} {w k : ℕ} (f : (Fin (w + k - 1) → α) → Fin w) :
    DecidablePred (Charged f) := fun c =>
  inferInstanceAs (Decidable ((f (firstWindow c) : ℕ) ≠ f (secondWindow c) + 1))

/-! ### Contexts of a string -/

/-- The string `0 1 1 0 1` with `m = 3` contexts for `w = 2`, `k = 1`. -/
def sL : Fin (3 + (2 + 1 - 1)) → Fin 2 := ![0, 1, 1, 0, 1]

/-- The context at start `1` of `sL` is `1 1 0`. -/
example : context (w := 2) (k := 1) sL 1 (by norm_num) = ![1, 1, 0] := by decide

/-- The contexts at starts `0` and `1` of `sL` differ. -/
example : context (w := 2) (k := 1) sL 0 (by norm_num) ≠ context (w := 2) (k := 1) sL 1
    (by norm_num) := by decide

/-- The last context of `sL` starts at `2` and is `1 0 1`. -/
example : context (w := 2) (k := 1) sL 2 (by norm_num) = ![1, 0, 1] := by decide

/-- The first window of the context at start `1` is the window `W_1 = 1 1`. -/
example : firstWindow (context (w := 2) (k := 1) sL 1 (by norm_num)) = ![1, 1] := by decide

/-- The second window of the context at start `1` is the window `W_2 = 1 0`. -/
example : secondWindow (context (w := 2) (k := 1) sL 1 (by norm_num)) = ![1, 0] := by decide

/-! ### Selected positions and charged contexts of computable schemes -/

/-- The scheme with `w = 2`, `k = 1` that always selects the first `1`-mer of a window. -/
def f0 : (Fin (2 + 1 - 1) → Fin 2) → Fin 2 := fun _ => 0

/-- The scheme with `w = 2`, `k = 1` that selects the leftmost `1` of a window, or its second
`1`-mer when the window has no `1` first. -/
def fL : (Fin (2 + 1 - 1) → Fin 2) → Fin 2 := fun W => if W 0 = 1 then 0 else 1

/-- `f0` selects the `4` positions `0, 1, 2, 3` of `sL`. -/
theorem selectedCount_f0 : selectedCount f0 sL = 4 := by decide

/-- `fL` selects the `3` positions `1, 2, 4` of `sL`. -/
theorem selectedCount_fL : selectedCount fL sL = 3 := by decide

/-- `fL` does not select `4` positions of `sL`. -/
example : selectedCount fL sL ≠ 4 := by decide

/-- Every context of `sL` is charged for `f0`. -/
theorem chargedCount_f0 : chargedCount f0 sL = 3 := by
  unfold chargedCount
  convert (by decide : (univ.filter fun i : Fin 3 => Charged f0 (context sL i i.2)).card = 3)

/-- Two of the three contexts of `sL` are charged for `fL`: `0 1 1` selects position `1` twice. -/
theorem chargedCount_fL : chargedCount fL sL = 2 := by
  unfold chargedCount
  convert (by decide : (univ.filter fun i : Fin 3 => Charged fL (context sL i i.2)).card = 2)

/-- The context `0 1 1` at start `0` of `sL` is not charged for `fL`. -/
example : ¬ Charged fL (context sL 0 (by norm_num)) := by decide

/-- The context `1 1 0` at start `1` of `sL` is charged for `fL`. -/
example : Charged fL (context sL 1 (by norm_num)) := by decide

/-- `fL` is forward. -/
theorem isForward_fL : IsForward fL := by
  unfold IsForward
  decide

/-- Lemma 2 for `fL` on `sL`: `3 = 2 + 1`. -/
example : selectedCount fL sL = chargedCount fL sL + 1 :=
  selectedCount_eq_chargedCount_add_one isForward_fL sL

/-- Lemma 2 for `f0` on `sL`, checked on the computed values. -/
example : selectedCount f0 sL = chargedCount f0 sL + 1 := by
  rw [selectedCount_f0, chargedCount_f0]

/-- The specific density of `f0` on `sL` is `4 / 5`: `4` positions over the length `5`. -/
theorem specificDensity_f0 : specificDensity f0 sL = 4 / 5 := by
  unfold specificDensity
  rw [selectedCount_f0]
  norm_num

/-- The specific density divides by the length `5`, not by the `4` windows of `sL`. -/
example : specificDensity f0 sL ≠ 1 := by
  rw [specificDensity_f0]
  norm_num

/-- The specific density of `fL` on `sL` is `3 / 5`. -/
example : specificDensity fL sL = 3 / 5 := by
  unfold specificDensity
  rw [selectedCount_fL]
  norm_num

/-- The string `0 1 1 0 1` with `m = 2` contexts for `w = 2`, `k = 2`. -/
def sK : Fin (2 + (2 + 2 - 1)) → Fin 2 := ![0, 1, 1, 0, 1]

/-- The scheme with `w = 2`, `k = 2` that always selects the first `2`-mer of a window. -/
def g0 : (Fin (2 + 2 - 1) → Fin 2) → Fin 2 := fun _ => 0

/-- `g0` selects the `3` positions `0, 1, 2` of `sK`. -/
theorem selectedCount_g0 : selectedCount g0 sK = 3 := by decide

/-- With `k = 2` the specific density of `g0` on `sK` is `3 / 5`: it divides by the length `5`,
while `sK` has only `4` `2`-mers. -/
example : specificDensity g0 sK = 3 / 5 := by
  unfold specificDensity
  rw [selectedCount_g0]
  norm_num

/-- `particularDensity` divides the same `3` positions by the `4` `2`-mers of `sK`. -/
example : particularDensity g0 sK = 3 / 4 := by
  unfold particularDensity
  rw [show ((range (2 + 1)).image (selPos g0 sK)).card = 3 from selectedCount_g0]
  norm_num

/-- A scheme with `w = 3`, `k = 1` that jumps back: it selects the third `1`-mer of a window
starting `0 0`, and the first one otherwise. -/
def fN : (Fin (3 + 1 - 1) → Fin 2) → Fin 3 := fun W => if W 0 = 0 ∧ W 1 = 0 then 2 else 0

/-- The string `0 0 1 1 1` with `m = 2` contexts for `w = 3`, `k = 1`. -/
def sN : Fin (2 + (3 + 1 - 1)) → Fin 2 := ![0, 0, 1, 1, 1]

/-- `fN` is not forward: in the context `0 0 1 1` it moves from position `2` back to `1`. -/
theorem not_isForward_fN : ¬ IsForward fN := fun h => absurd (h ![0, 0, 1, 1]) (by decide)

/-- Without the forward hypothesis Lemma 2 fails: `fN` selects positions `2, 1, 2` of `sN`, so `2`
distinct positions, while both contexts of `sN` are charged. -/
example : selectedCount fN sN = 2 ∧ chargedCount fN sN = 2 ∧
    selectedCount fN sN ≠ chargedCount fN sN + 1 := by
  have h1 : selectedCount fN sN = 2 := by decide
  have h2 : chargedCount fN sN = 2 := by
    unfold chargedCount
    convert (by decide : (univ.filter fun i : Fin 2 => Charged fN (context sN i i.2)).card = 2)
  exact ⟨h1, h2, by rw [h1, h2]; decide⟩

/-! ### Distinct `k`-mers and the last `k`-mer -/

/-- The context `0 1 1`: `1`-mers `0, 1, 1`. -/
def c011 : Fin (2 + 1) → Fin 2 := ![0, 1, 1]

/-- The context `0 1 0`: its last `1`-mer equals its first one. -/
def c010 : Fin (2 + 1) → Fin 2 := ![0, 1, 0]

/-- The context `1 1 0`: its last `1`-mer occurs once. -/
def c110 : Fin (2 + 1) → Fin 2 := ![1, 1, 0]

/-- The constant context `0 0 0`. -/
def c000 : Fin (2 + 1) → Fin 2 := fun _ => 0

/-- The context `0 1 2` over `Fin 3`: three distinct `1`-mers. -/
def c012 : Fin (2 + 1) → Fin 3 := ![0, 1, 2]

/-- The context `0 1 0 1` for `w = 2`, `k = 2`: `2`-mers `01, 10, 01`. -/
def d0101 : Fin (2 + 2) → Fin 2 := ![0, 1, 0, 1]

/-- The context `0 1 0 0` for `w = 3`, `k = 1`: `u = 2` and a repeated last `1`-mer. -/
def e0100 : Fin (3 + 1) → Fin 2 := ![0, 1, 0, 0]

/-- The constant context `0 0 0 0` for `w = 3`, `k = 1`. -/
def e0000 : Fin (3 + 1) → Fin 2 := fun _ => 0

example : tmerSet c011 1 = {![0], ![1]} := by decide
example : tmerSet c110 1 = {![0], ![1]} := by decide
example : tmerSet c000 1 = {![0]} := by decide
example : tmerSet d0101 2 = {![0, 1], ![1, 0]} := by decide
example : tmerSet d0101 3 = {![0, 1, 0], ![1, 0, 1]} := by decide
example : tmerSet d0101 5 = ∅ := by decide
example : tmerSet c011 0 = {![]} := by decide

example : numDistinctTmers c011 1 = 2 := by decide
example : numDistinctTmers c010 1 = 2 := by decide
example : numDistinctTmers c110 1 = 2 := by decide
example : numDistinctTmers c000 1 = 1 := by decide
example : numDistinctTmers c012 1 = 3 := by decide
example : numDistinctTmers d0101 2 = 2 := by decide
example : numDistinctTmers e0100 1 = 2 := by decide
example : numDistinctTmers e0000 1 = 1 := by decide
example : numDistinctTmers c011 4 = 0 := by decide
example : numDistinctTmers c011 3 = 1 := by decide
example : numDistinctTmers c011 2 = 2 := by decide

example : ¬ LastKmerUnique c011 := by decide
example : ¬ LastKmerUnique c010 := by decide
example : LastKmerUnique c110 := by decide
example : ¬ LastKmerUnique c000 := by decide
example : LastKmerUnique c012 := by decide
example : ¬ LastKmerUnique d0101 := by decide
example : ¬ LastKmerUnique e0100 := by decide

/-- The context `0 1 1 0` for `w = 2`, `k = 2`: `2`-mers `01, 11, 10`. -/
def d0110 : Fin (2 + 2) → Fin 2 := ![0, 1, 1, 0]

/-- The last `2`-mer `10` of `0 1 1 0` occurs once (`w = 2`, `k = 2`). -/
example : LastKmerUnique d0110 := by decide

/-- The context `0 1 2` has no repeated `1`-mer. -/
theorem not_hasRepeatedTmer_c012 : ¬ HasRepeatedTmer c012 1 := by
  rintro ⟨x, y, hx, hy, hne, h⟩
  have h0 := congrFun h 0
  have : x ≤ 2 := by omega
  have : y ≤ 2 := by omega
  interval_cases x <;> interval_cases y <;>
    first | exact hne rfl | exact absurd h0 (by decide +revert)

/-- All `1`-mers of `0 1 2` are distinct, so it has `w + 1 = 3` of them. -/
example : numDistinctTmers c012 1 = 2 + 1 + 1 - 1 :=
  (numDistinctTmers_eq_iff_not_hasRepeatedTmer c012 1).2 not_hasRepeatedTmer_c012

/-- `0 1 1` has the repeated `1`-mer `1` at starts `1` and `2`. -/
example : HasRepeatedTmer c011 1 := ⟨1, 2, by norm_num, by norm_num, by norm_num, by decide⟩

/-! ### Energies computed from the definition -/

/-- `w = 2 ≥ 1`. -/
theorem hw2 : 0 < 2 := by norm_num

/-- `w = 3 ≥ 1`. -/
theorem hw3 : 0 < 3 := by norm_num

/-- A context with three distinct `1`-mers has energy `2 / 3`, directly from the definition and
`expect_charged_of_not_hasRepeatedTmer`. -/
theorem energy_c012 : energy hw2 c012 = 2 / 3 := by
  unfold energy
  rw [expect_charged_of_not_hasRepeatedTmer hw2 c012 not_hasRepeatedTmer_c012]
  norm_num

/-- The constant context is charged under every order: both windows select their first `1`-mer,
at positions `0` and `1`. -/
theorem charged_c000 (π : Equiv.Perm (Fin 1 → Fin 2)) :
    Charged (minimizerScheme hw2 (randomOrder π)) c000 := by
  refine (charged_minimizerScheme_iff_minimizerPos hw2 _ c000).2 (Or.inl ?_)
  exact minimizerPos_eq _ c000 0 (by norm_num) (fun z hz => le_of_eq rfl)
    (fun z _ hz => absurd hz (Nat.not_lt_zero _))

/-- The constant context has energy `1`, directly from the definition. -/
theorem energy_c000 : energy hw2 c000 = 1 := by
  unfold energy
  simp [charged_c000]

/-- The constant context of `w = 3` is charged under every order. -/
theorem charged_e0000 (π : Equiv.Perm (Fin 1 → Fin 2)) :
    Charged (minimizerScheme hw3 (randomOrder π)) e0000 := by
  refine (charged_minimizerScheme_iff_minimizerPos hw3 _ e0000).2 (Or.inl ?_)
  exact minimizerPos_eq _ e0000 0 (by norm_num) (fun z hz => le_of_eq rfl)
    (fun z _ hz => absurd hz (Nat.not_lt_zero _))

/-- The constant context of `w = 3` has energy `1`, directly from the definition. -/
theorem energy_e0000 : energy hw3 e0000 = 1 := by
  unfold energy
  simp [charged_e0000]

/-- In `0 1 1` the last `1`-mer ties with the middle one, so the leftmost smallest `1`-mer never
starts at `w = 2`. -/
example (π : Equiv.Perm (Fin 1 → Fin 2)) : minimizerPos (randomOrder π) c011 ≠ 2 := by
  intro h
  obtain ⟨h', -, hlt⟩ := minimizerPos_spec (randomOrder π) c011 (by norm_num)
  have key := hlt 1 (by norm_num) (by omega)
  have e : ∀ q (hq : q + 1 ≤ 2 + 1), q = 2 → tmer c011 1 q hq = tmer c011 1 1 (by norm_num) := by
    rintro q hq rfl
    decide +revert
  rw [e _ h' h] at key
  exact lt_irrefl _ key

/-! ### Lemma 4 on the fixtures -/

/-- `0 1 1`: `u = 2` and the last `1`-mer is repeated, so `E = 1 / 2`. -/
theorem energy_c011 : energy hw2 c011 = 1 / 2 := by
  rw [energy_eq, ite_eq_right (by decide : ¬ LastKmerUnique c011),
    show numDistinctTmers c011 1 = 2 by decide]
  norm_num

/-- `0 1 0`: `u = 2` and the last `1`-mer equals the first, so `E = 1 / 2`. -/
theorem energy_c010 : energy hw2 c010 = 1 / 2 := by
  rw [energy_eq, ite_eq_right (by decide : ¬ LastKmerUnique c010),
    show numDistinctTmers c010 1 = 2 by decide]
  norm_num

/-- `1 1 0`: `u = 2` and the last `1`-mer occurs once, so `E = 2 / 2 = 1`. -/
theorem energy_c110 : energy hw2 c110 = 1 := by
  rw [energy_eq, ite_eq_left (by decide : LastKmerUnique c110),
    show numDistinctTmers c110 1 = 2 by decide]
  norm_num

/-- `0 1 0 0` with `w = 3`: `u = 2` and a repeated last `1`-mer, so `E = 1 / 2 = 2 / (w + 1)`. -/
theorem energy_e0100 : energy hw3 e0100 = 1 / 2 := by
  rw [energy_eq, ite_eq_right (by decide : ¬ LastKmerUnique e0100),
    show numDistinctTmers e0100 1 = 2 by decide]
  norm_num

/-- `0 1 0 1` with `w = 2`, `k = 2`: `u = 2` and a repeated last `2`-mer, so `E = 1 / 2`. -/
example : energy hw2 d0101 = 1 / 2 := by
  rw [energy_eq, ite_eq_right (by decide : ¬ LastKmerUnique d0101),
    show numDistinctTmers d0101 2 = 2 by decide]
  norm_num

/-- Lemma 4 agrees with the direct computation on the constant context: `1 / 1`. -/
example : (if LastKmerUnique c000 then (2 : ℝ) else 1) / (numDistinctTmers c000 1 : ℝ) = 1 := by
  rw [← energy_eq hw2, energy_c000]

/-- Lemma 4 agrees with the direct computation on `0 1 2`: `2 / 3`. -/
example : (if LastKmerUnique c012 then (2 : ℝ) else 1) / (numDistinctTmers c012 1 : ℝ) = 2 / 3 := by
  rw [← energy_eq hw2, energy_c012]

/-- The energy of `0 1 1` is not the baseline `2 / 3`. -/
example : energy hw2 c011 ≠ 2 / 3 := by
  rw [energy_c011]
  norm_num

/-- The baseline energy of a context with distinct `k`-mers, by
`expect_charged_of_not_hasRepeatedTmer`. -/
example : energy hw2 c012 = 2 / ((2 : ℝ) + 1) :=
  expect_charged_of_not_hasRepeatedTmer hw2 c012 not_hasRepeatedTmer_c012

/-- In `0 1 1` the start `2` never holds the leftmost smallest `1`-mer: probability `0`. -/
example : 𝔼 π : Equiv.Perm (Fin 1 → Fin 2),
    (if minimizerPos (randomOrder π) c011 = 2 then (1 : ℝ) else 0) = 0 := by
  rw [expect_minimizerPos_eq_ite c011 (p := 2) (by norm_num), ite_eq_right (by decide)]
  norm_num

/-- In `0 1 1` the start `1` holds the leftmost smallest `1`-mer with probability `1 / 2`. -/
example : 𝔼 π : Equiv.Perm (Fin 1 → Fin 2),
    (if minimizerPos (randomOrder π) c011 = 1 then (1 : ℝ) else 0) = 1 / 2 := by
  rw [expect_minimizerPos_eq_ite c011 (p := 1) (by norm_num), ite_eq_left (by decide),
    show numDistinctTmers c011 1 = 2 by decide]
  norm_num

/-! ### Energy savers and spenders -/

/-- `0 1 1` saves energy: `1 / 2 < 2 / 3`. -/
theorem isEnergySaver_c011 : IsEnergySaver hw2 c011 := by
  unfold IsEnergySaver
  rw [energy_c011]
  norm_num

/-- `0 1 1` does not spend energy. -/
example : ¬ IsEnergySpender hw2 c011 := by
  unfold IsEnergySpender
  rw [energy_c011]
  norm_num

/-- `1 1 0` spends energy: `2 / 3 < 1`. -/
theorem isEnergySpender_c110 : IsEnergySpender hw2 c110 := by
  unfold IsEnergySpender
  rw [energy_c110]
  norm_num

/-- `1 1 0` does not save energy. -/
example : ¬ IsEnergySaver hw2 c110 := by
  unfold IsEnergySaver
  rw [energy_c110]
  norm_num

/-- The baseline context `0 1 2` neither saves nor spends energy. -/
example : ¬ IsEnergySaver hw2 c012 ∧ ¬ IsEnergySpender hw2 c012 := by
  unfold IsEnergySaver IsEnergySpender
  rw [energy_c012]
  norm_num

/-- `0 1 0 0` with `w = 3` sits exactly at the baseline `1 / 2 = 2 / 4`: neither a saver nor a
spender. -/
example : ¬ IsEnergySaver hw3 e0100 ∧ ¬ IsEnergySpender hw3 e0100 := by
  unfold IsEnergySaver IsEnergySpender
  rw [energy_e0100]
  norm_num

/-- The constant context with `w = 3` spends energy: `2 / 4 < 1`. -/
example : IsEnergySpender hw3 e0000 := by
  unfold IsEnergySpender
  rw [energy_e0000]
  norm_num

/-- The saver characterization on `0 1 1`: a repeated last `1`-mer and `3 < 2 · 2`. -/
example : ¬ LastKmerUnique c011 ∧ 2 + 1 < 2 * numDistinctTmers c011 1 :=
  (isEnergySaver_iff hw2 c011).1 isEnergySaver_c011

/-- The saver characterization rules out `0 1 0 0` with `w = 3`: `4 = 2 · 2`. -/
example : ¬ IsEnergySaver hw3 e0100 := by
  rw [isEnergySaver_iff]
  decide

/-- The spender characterization on `1 1 0`: a unique last `1`-mer and `u = 2 < 3`. -/
example : IsEnergySpender hw2 c110 := (isEnergySpender_iff hw2 c110).2 (Or.inl (by decide))

/-- The spender characterization on the constant context with `w = 3`: a repeated last `1`-mer
and `2 · 1 < 4`. -/
example : IsEnergySpender hw3 e0000 := (isEnergySpender_iff hw3 e0000).2 (Or.inr (by decide))

/-- The spender characterization rules out `0 1 2`. -/
example : ¬ IsEnergySpender hw2 c012 := by
  rw [isEnergySpender_iff]
  decide

/-! ### Energies of a string -/

/-- The string `0 1 1 0` with `m = 2` contexts `0 1 1` and `1 1 0` for `w = 2`, `k = 1`. -/
def s0110 : Fin (2 + (2 + 1 - 1)) → Fin 2 := ![0, 1, 1, 0]

/-- The contexts of `s0110`. -/
theorem context_s0110 : context s0110 0 (by norm_num) = c011 ∧
    context s0110 1 (by norm_num) = c110 := by
  constructor <;> decide

/-- The initial energy of `0 1 1 0` is `1 / 2 + 1 = 3 / 2`. -/
theorem initialEnergy_s0110 : initialEnergy hw2 s0110 = 3 / 2 := by
  unfold initialEnergy
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one]
  rw [context_s0110.1, context_s0110.2, energy_c011, energy_c110]
  norm_num

/-- The energy deficit of `0 1 1 0` is `2 / 3 - 1 / 2 = 1 / 6`, from its saver `0 1 1`. -/
theorem energyDeficit_s0110 : energyDeficit hw2 s0110 = 1 / 6 := by
  unfold energyDeficit
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one]
  rw [context_s0110.1, context_s0110.2, energy_c011, energy_c110]
  norm_num

/-- The energy surplus of `0 1 1 0` is `1 - 2 / 3 = 1 / 3`, from its spender `1 1 0`. -/
theorem energySurplus_s0110 : energySurplus hw2 s0110 = 1 / 3 := by
  unfold energySurplus
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one]
  rw [context_s0110.1, context_s0110.2, energy_c011, energy_c110]
  norm_num

/-- On `0 1 1 0`: `E_0 = 2 m / (w + 1) - D + X`. -/
example : initialEnergy hw2 s0110 =
    2 * 2 / ((2 : ℝ) + 1) - energyDeficit hw2 s0110 + energySurplus hw2 s0110 := by
  rw [initialEnergy_s0110, energyDeficit_s0110, energySurplus_s0110]
  norm_num

/-- Lemma 3 on `0 1 1 0`: the random minimizer selects `5 / 2` positions in expectation. -/
example : 𝔼 π : Equiv.Perm (Fin 1 → Fin 2),
    (selectedCount (minimizerScheme hw2 (randomOrder π)) s0110 : ℝ) = 5 / 2 := by
  rw [expect_selectedCount_minimizerScheme, initialEnergy_s0110]
  norm_num

/-- The string `0 0 0 0` with `m = 2` constant contexts for `w = 2`, `k = 1`. -/
def s0000 : Fin (2 + (2 + 1 - 1)) → Fin 2 := fun _ => 0

/-- The constant string has initial energy `2`, no deficit and surplus `2 (1 - 2 / 3) = 2 / 3`. -/
example : initialEnergy hw2 s0000 = 2 ∧ energyDeficit hw2 s0000 = 0 ∧
    energySurplus hw2 s0000 = 2 / 3 := by
  have h : ∀ i (hi : i < 2), context s0000 i hi = c000 := fun _ _ => rfl
  unfold initialEnergy energyDeficit energySurplus
  simp only [h, energy_c000, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-! ### The baseline along periodic strings -/

/-- The periodic string `0 1 2 0 1 2 …` over `Fin 3` of length `m + 2`. -/
def per3 (m : ℕ) : Fin (m + (2 + 1 - 1)) → Fin 3 := fun j => ⟨j % 3, Nat.mod_lt _ (by norm_num)⟩

/-- Every context of `per3 m` has three distinct `1`-mers. -/
theorem per3_context (m i : ℕ) (hi : i < m) :
    ¬ HasRepeatedTmer (context (w := 2) (k := 1) (per3 m) i hi) 1 := by
  rintro ⟨x, y, hx, hy, hne, h⟩
  have h0 := congrArg Fin.val (congrFun h 0)
  simp only [tmer, context, per3] at h0
  omega

/-- The expected number of positions selected in `per3 3` is `1 + 3 · 2 / 3 = 3`. -/
example : 𝔼 π : Equiv.Perm (Fin 1 → Fin 3),
    (selectedCount (minimizerScheme hw2 (randomOrder π)) (per3 3) : ℝ) = 3 := by
  rw [expect_selectedCount_of_forall_not_hasRepeatedTmer hw2 _ (per3_context 3)]
  norm_num

/-- The expected specific density of the random minimizer on `per3 m` tends to `2 / 3`. -/
example : Tendsto (fun m => 𝔼 π : Equiv.Perm (Fin 1 → Fin 3),
    specificDensity (minimizerScheme hw2 (randomOrder π)) (per3 m)) atTop (𝓝 (2 / 3)) := by
  have := tendsto_expect_specificDensity_of_forall_not_hasRepeatedTmer hw2 per3 per3_context
  norm_num at this
  exact this

/-! ### Probability bounds -/

/-- Lemma 5 with `σ = 4`, `w = 10`, `k = 6`: at most `10 / 4 ^ 6 = 5 / 2048`. -/
example : uniformProb (10 + 6) (IsEnergySaver (α := Fin 4) (by norm_num : 0 < 10)) ≤
    5 / 2048 := by
  have := uniformProb_isEnergySaver_le (α := Fin 4) (k := 6) (by norm_num : 0 < 10)
  norm_num at this
  exact this

/-- Lemma 6 with `σ = 4`, `w = 10`, `k = 6`: at most `10 · 11 / (2 · 4 ^ 6) = 55 / 4096`. -/
example : uniformProb (10 + 6) (IsEnergySpender (α := Fin 4) (by norm_num : 0 < 10)) ≤
    55 / 4096 := by
  have := uniformProb_isEnergySpender_le (α := Fin 4) (k := 6) (by norm_num : 0 < 10)
  norm_num at this
  exact this

end DomainsTest.Biology.ComputationalBiology.MinimizerContextEnergy
