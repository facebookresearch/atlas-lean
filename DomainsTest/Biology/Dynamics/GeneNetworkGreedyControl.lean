/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.GeneNetworkGreedyControl
import Mathlib.Tactic.NormNum

/-!
# Tests for conservative steady-state-distribution control

A one-gene chain has rows `(4/5, 1/5)` and `(3/5, 2/5)`.
Controlling the true state reduces its stationary mass from `1/4` to `1/5`;
controlling the false state instead gives true-state mass `2/5`.

## Main results

The examples apply
`WantedExt.Biology.GeneNetworkGreedyControlWanted.undesirableMass_cssdMono`
to normalized stationary vectors at distinct indices and at equal indices.

## References

X. Qian, I. Ivanov, N. Ghaffari and E. R. Dougherty, "Intervention in gene
regulatory networks via greedy control policies based on long-run behavior", BMC Systems
Biology 3 (2009), 61, Theorem 4, https://doi.org/10.1186/1752-0509-3-61.
-/

namespace DomainsTest.Biology.Dynamics.GeneNetworkGreedyControl

open Matrix
open WantedExt.Biology.GeneNetworkGreedyControlWanted
open WantedExt.Biology.GeneNetworkRankOneWanted
private theorem sum_states (f : (Fin 1 → Bool) → ℝ) :
    ∑ x, f x = f (fun _ => false) + f (fun _ => true) := by
  have h := Fintype.sum_equiv (Equiv.piUnique (fun _ : Fin 1 => Bool)) f
    (fun b => f (fun _ => b)) (by
      intro x
      congr 1
      ext i
      exact congrArg x (Subsingleton.elim i default))
  simpa [add_comm] using h
private theorem state_eq (x y : Fin 1 → Bool) : x = y ↔ x 0 = y 0 := by
  constructor
  · intro h; rw [h]
  · intro h
    ext i
    simpa only [Subsingleton.elim i (0 : Fin 1)] using h
private noncomputable def p0 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℝ :=
  fun x y => if x 0 then (if y 0 then 2 / 5 else 3 / 5)
    else (if y 0 then 1 / 5 else 4 / 5)
private noncomputable def pi0 : (Fin 1 → Bool) → ℝ :=
  fun y => if y 0 then 1 / 4 else 3 / 4
private noncomputable def z0 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℝ :=
  fun x y => if x 0 then (if y 0 then 19 / 16 else -(3 / 16))
    else (if y 0 then -(1 / 16) else 17 / 16)
private theorem initial_stationary : pi0 ᵥ* p0 = pi0 := by
  ext y
  simp only [vecMul, dotProduct, sum_states]
  cases h : y 0 <;> norm_num [pi0, p0, h]
private theorem initial_fundamental : z0 = fundamentalMatrix p0 pi0 := by
  symm
  apply inv_eq_left_inv
  ext x y
  simp only [Matrix.mul_apply, sum_states]
  cases hx : x 0 <;> cases hy : y 0 <;>
    norm_num [p0, pi0, z0, vecMulVec, Matrix.one_apply, state_eq, hx, hy]
private theorem cand_formula (x y : Fin 1 → Bool) :
    rankOnePiUpdate pi0 z0 (Pi.single x 1) (flipPerturb p0 p0 0 x) y =
      if x 0 then (if y 0 then 1 / 5 else 4 / 5)
      else (if y 0 then 2 / 5 else 3 / 5) := by
  cases hx : x 0 <;> cases hy : y 0 <;>
    norm_num [rankOnePiUpdate, pi0, z0, flipPerturb, flipGene, p0,
      Pi.single_apply, state_eq, vecMul, mulVec, dotProduct, sum_states, hx, hy]
private theorem flip_formula (x u v : Fin 1 → Bool) :
    flipRow p0 p0 0 x u v =
      if x 0 then (if v 0 then 1 / 5 else 4 / 5)
      else (if v 0 then 2 / 5 else 3 / 5) := by
  cases hx : x 0 <;> cases hu : u 0 <;> cases hv : v 0 <;>
    norm_num [flipRow, flipGene, p0, Pi.single_apply, state_eq, vecMulVec, hx, hu, hv]

private noncomputable def transition (k : ℕ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℝ :=
  if k = 0 then p0 else flipRow p0 p0 0 (fun _ => true)

private noncomputable def distribution (k : ℕ) : (Fin 1 → Bool) → ℝ :=
  if k = 0 then pi0 else
    rankOnePiUpdate pi0 z0 (Pi.single (fun _ => true) 1)
      (flipPerturb p0 p0 0 (fun _ => true))

private noncomputable def fundamental (k : ℕ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℝ :=
  if k = 0 then z0 else
    rankOneZUpdate pi0 z0 (Pi.single (fun _ => true) 1)
      (flipPerturb p0 p0 0 (fun _ => true))

private noncomputable def candidate (k : ℕ) (x : Fin 1 → Bool) : (Fin 1 → Bool) → ℝ :=
  rankOnePiUpdate (distribution k) (fundamental k) (Pi.single x 1)
    (flipPerturb (transition k) (transition 0) 0 x)

private theorem initial_valid : p0 ∈ rowStochastic ℝ _ ∧ p0.IsIrreducible := by
  have hpos : ∀ x y, 0 < p0 x y := by
    intro x y
    cases hx : x 0 <;> cases hy : y 0 <;> norm_num [p0, hx, hy]
  have hP : p0 ∈ rowStochastic ℝ _ := by
    apply mem_rowStochastic_iff_sum.2
    refine ⟨fun x y => (hpos x y).le, ?_⟩
    intro x
    rw [sum_states]
    cases hx : x 0 <;> norm_num [p0, hx]
  refine ⟨hP, (isIrreducible_iff_exists_pow_pos (fun x y => (hpos x y).le)).2 ?_⟩
  intro x y
  exact ⟨1, by norm_num, by simpa using hpos x y⟩

private theorem candidate_valid (x : Fin 1 → Bool) :
    flipRow p0 p0 0 x ∈ rowStochastic ℝ _ ∧ (flipRow p0 p0 0 x).IsIrreducible := by
  have hpos : ∀ u v, 0 < flipRow p0 p0 0 x u v := by
    intro u v
    rw [flip_formula]
    cases hx : x 0 <;> cases hv : v 0 <;> norm_num [hx, hv]
  have hP : flipRow p0 p0 0 x ∈ rowStochastic ℝ _ := by
    apply mem_rowStochastic_iff_sum.2
    refine ⟨fun u v => (hpos u v).le, ?_⟩
    intro u
    rw [sum_states]
    simp only [flip_formula]
    cases hx : x 0 <;> norm_num [hx]
  refine ⟨hP, (isIrreducible_iff_exists_pow_pos (fun u v => (hpos u v).le)).2 ?_⟩
  intro u v
  exact ⟨1, by norm_num, by simpa using hpos u v⟩

private theorem fixture_comparisons : ∀ i j : ℕ, i ≤ j → j ≤ 1 →
    ∀ ρ₁ ρ₂ : (Fin 1 → Bool) → ℝ,
      (∑ y, ρ₁ y = 1) → ρ₁ ᵥ* transition i = ρ₁ →
      (∑ y, ρ₂ y = 1) → ρ₂ ᵥ* transition j = ρ₂ →
      undesirableMass {fun _ => true} ρ₂ ≤ undesirableMass {fun _ => true} ρ₁ := by
  classical
  apply undesirableMass_cssdMono 0 {fun _ => true} 1 transition (fun _ _ => true)
    distribution fundamental candidate
  · intro k _
    by_cases hk : k = 0
    · simpa [transition, hk] using initial_valid.1
    · simpa [transition, hk] using (candidate_valid (fun _ => true)).1
  · intro k _
    by_cases hk : k = 0
    · simpa [transition, hk] using initial_valid.2
    · simpa [transition, hk] using (candidate_valid (fun _ => true)).2
  · intro y
    cases hy : y 0 <;> norm_num [distribution, pi0, hy]
  · norm_num [distribution, sum_states, pi0]
  · simpa [distribution, transition] using initial_stationary
  · simpa [distribution, transition, fundamental] using initial_fundamental
  · intro k hk
    have : k = 0 := by omega
    subst k
    simp [transition]
  · intro k hk j hj
    omega
  · intro k hk y _
    have : k = 0 := by omega
    subst k
    simpa [transition] using candidate_valid y
  · intro k hk
    have : k = 0 := by omega
    subst k
    simp [distribution, fundamental, transition]
  · intro k hk
    have : k = 0 := by omega
    subst k
    simp [distribution, fundamental, transition]
  · intro k _ y _
    rfl
  · intro k hk y _
    have : k = 0 := by omega
    subst k
    cases hy : y 0 <;>
      norm_num [undesirableMass, candidate, distribution, fundamental, transition,
        cand_formula, hy]
  · intro k hk
    have : k = 0 := by omega
    subst k
    norm_num [undesirableMass, candidate, distribution, fundamental, transition,
      cand_formula, pi0]

example (ρ₀ ρ₁ : (Fin 1 → Bool) → ℝ)
    (h₀ : ∑ y, ρ₀ y = 1) (hs₀ : ρ₀ ᵥ* transition 0 = ρ₀)
    (h₁ : ∑ y, ρ₁ y = 1) (hs₁ : ρ₁ ᵥ* transition 1 = ρ₁) :
    ρ₁ (fun _ => true) ≤ ρ₀ (fun _ => true) := by
  simpa [undesirableMass] using
    fixture_comparisons 0 1 (by omega) (by omega) ρ₀ ρ₁ h₀ hs₀ h₁ hs₁

example (ρ₁ ρ₂ : (Fin 1 → Bool) → ℝ)
    (h₁ : ∑ y, ρ₁ y = 1) (hs₁ : ρ₁ ᵥ* transition 1 = ρ₁)
    (h₂ : ∑ y, ρ₂ y = 1) (hs₂ : ρ₂ ᵥ* transition 1 = ρ₂) :
    ρ₁ (fun _ => true) = ρ₂ (fun _ => true) := by
  apply le_antisymm
  · simpa [undesirableMass] using
      fixture_comparisons 1 1 (by omega) (by omega) ρ₂ ρ₁ h₂ hs₂ h₁ hs₁
  · simpa [undesirableMass] using
      fixture_comparisons 1 1 (by omega) (by omega) ρ₁ ρ₂ h₁ hs₁ h₂ hs₂

example : distribution 0 (fun _ => true) = 1 / 4 ∧
    distribution 1 (fun _ => true) = 1 / 5 ∧
    candidate 0 (fun _ => false) (fun _ => true) = 2 / 5 := by
  norm_num [distribution, candidate, fundamental, transition, cand_formula, pi0]

end DomainsTest.Biology.Dynamics.GeneNetworkGreedyControl
