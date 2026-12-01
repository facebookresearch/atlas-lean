/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.SupercriticalSampling

/-!
# Tests for Schweinsberg's supercritical sampling model

Two individuals (`N = 2`). With one potential offspring each (`x = (1, 1)`), the sample is all
of them in random order: each bijection has weight `1 / 2` and the constant map weight `0`. With
both potential offspring from the first individual (`x = (2, 0)`), the first individual is the
parent of both children. With no potential offspring (`x = (0, 0)`, `S < N`) the population is
unchanged: the parent map is a uniformly random bijection. With `p` the point mass at `1`, every
individual has exactly one potential offspring, and two children never share a parent: the
coalescence probability of the model is `0` for every population size. The weights of the
parent maps sum to `1`.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.SupercriticalSampling

open MathlibExt.Biology.PopulationGenetics.Coalescent.Cannings
open MathlibExt.Biology.PopulationGenetics.Coalescent.Cannings.CanningsModel
open Domains.Biology.PopulationGenetics.Coalescent.SupercriticalSampling

/-- One potential offspring each: the identity parent map has weight `1 / 2`. -/
example : sampleWeight ![1, 1] (id : Fin 2 → Fin 2) = 2⁻¹ := by
  have h : ∀ i : Fin 2, offspring (id : Fin 2 → Fin 2) i = 1 := by decide
  simp [sampleWeight, h, Fin.sum_univ_two, Nat.descFactorial]

/-- One potential offspring each: two children never share a parent. -/
example : sampleWeight ![1, 1] (fun _ : Fin 2 => (0 : Fin 2)) = 0 := by
  have h0 : offspring (fun _ : Fin 2 => (0 : Fin 2)) 0 = 2 := by decide
  simp [sampleWeight, h0, Fin.sum_univ_two, Fin.prod_univ_two, Nat.descFactorial]

/-- Both potential offspring from the first individual: it is the parent of both children. -/
example : sampleWeight ![2, 0] (fun _ : Fin 2 => (0 : Fin 2)) = 1 := by
  have h0 : offspring (fun _ : Fin 2 => (0 : Fin 2)) 0 = 2 := by decide
  have h1 : offspring (fun _ : Fin 2 => (0 : Fin 2)) 1 = 0 := by decide
  simp [sampleWeight, h0, h1, Fin.sum_univ_two, Fin.prod_univ_two, Nat.descFactorial,
    ENNReal.div_self]

/-- No potential offspring (`S < N`): the population is unchanged, and each of the two bijections
has weight `1 / 2!`. -/
example : sampleWeight ![0, 0] (id : Fin 2 → Fin 2) = 2⁻¹ := by
  simp [sampleWeight, Fin.sum_univ_two, Function.injective_id, Nat.factorial]

/-- No potential offspring (`S < N`): the population is unchanged, so two children never share a
parent. -/
example : sampleWeight ![0, 0] (fun _ : Fin 2 => (0 : Fin 2)) = 0 := by
  have h : ¬Function.Injective (fun _ : Fin 2 => (0 : Fin 2)) := fun h =>
    absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide)
  simp [sampleWeight, Fin.sum_univ_two, h]

/-- Three potential offspring for two children (`x = (2, 1)`): the weights of the four parent
maps sum to `1`. -/
example : ∑ f, sampleWeight ![2, 1] f = 1 := sum_sampleWeight _

/-- With exactly one potential offspring each (`p` the point mass at `1`), the parent map is a
uniformly random bijection, and two children never share a parent: the coalescence probability
is `0`. -/
example (N : ℕ) : (supercriticalSampling (PMF.pure 1) N).coalProb = 0 := by
  -- The law of the parent map is the weight of `x = (1, …, 1)`.
  have hlaw : ∀ f, (supercriticalSampling (PMF.pure 1) N).law f = sampleWeight (fun _ => 1) f := by
    intro f
    rw [supercriticalSampling_law_apply, tsum_eq_single (fun _ => 1)]
    · simp
    · intro x hx
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      rw [prod_eq_zero (mem_univ i) (by simp [PMF.pure_apply, hi]), zero_mul]
  -- A parent map in which children `0` and `1` share a parent has weight `0`.
  have hzero : ∀ (h2 : 2 ≤ N) (f : Fin N → Fin N),
      f ⟨0, by omega⟩ = f ⟨1, by omega⟩ → sampleWeight (fun _ => 1) f = 0 := by
    intro h2 f hf
    have hS : N ≤ ∑ _i : Fin N, 1 := by simp
    rw [sampleWeight, ite_eq_left hS]
    refine ENNReal.div_eq_zero_iff.2 (Or.inl (prod_eq_zero (mem_univ (f ⟨0, by omega⟩)) ?_))
    have h2le : 2 ≤ offspring f (f ⟨0, by omega⟩) := by
      unfold offspring
      have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin N)) ⊆
          univ.filter fun c => f c = f ⟨0, by omega⟩ := by
        intro c hc
        simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        · simp
        · simp [hf]
      calc 2 = #({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin N)) := by
              rw [card_pair (by simp [Fin.ext_iff])]
        _ ≤ _ := card_le_card hsub
    exact_mod_cast Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
  unfold coalProb mergeProb sampleProb
  split_ifs with h2
  · refine sum_eq_zero fun f _ => ?_
    split_ifs with hf
    · rw [hlaw, hzero h2 f (hf 0 1), ENNReal.toReal_zero, zero_mul]
    · rw [mul_zero]
  · rfl

end DomainsTest.Biology.PopulationGenetics.Coalescent.SupercriticalSampling
