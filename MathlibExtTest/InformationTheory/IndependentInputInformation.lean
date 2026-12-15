/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.IndependentInputInformation
import MathlibExt.InformationTheory.InformationMeasures
import Mathlib.Tactic.FinCases

/-! # Two independent bits and their parity -/

namespace InformationTheory.IndependentInputTests

open scoped ENNReal

private abbrev X := Fin 2 → Bool
private noncomputable abbrev seed := PMF.uniformFintype (Bool × Bool)
private def inputs (s : Bool × Bool) : X := ![s.1, s.2]
private def graph (s : Bool × Bool) : X × Bool := (inputs s, xor s.1 s.2)
private noncomputable abbrev p := seed.map graph
private noncomputable abbrev J (i : Fin 2) := p.map (fun t ↦ (t.1 i, t.2))

-- Either input bit together with parity is a uniform pair.
private lemma pair_law (i : Fin 2) : J i = seed := by
  classical
  ext ⟨u, v⟩
  fin_cases i <;> cases u <;> cases v <;>
    norm_num [J, p, PMF.map_comp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool,
      seed, PMF.uniformFintype_apply, Function.comp_def, graph, inputs]

private lemma fair_first : seed.map Prod.fst = PMF.uniformFintype Bool := by
  ext b
  rw [PMF.map_fst_apply]
  cases b <;> norm_num [seed, PMF.uniformFintype_apply, Fintype.sum_bool] <;>
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp <;>
    norm_num [ENNReal.toReal_add]

private lemma fair_second : seed.map Prod.snd = PMF.uniformFintype Bool := by
  ext b
  rw [PMF.map_snd_apply]
  cases b <;> norm_num [seed, PMF.uniformFintype_apply, Fintype.sum_bool] <;>
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp <;>
    norm_num [ENNReal.toReal_add]

private theorem independent_inputs (x : X) : p.map Prod.fst x =
    ∏ i, p.map (fun t ↦ t.1 i) (x i) := by
  have hbit (i : Fin 2) : p.map (fun t ↦ t.1 i) = PMF.uniformFintype Bool := by
    change p.map (Prod.fst ∘ fun t ↦ (t.1 i, t.2)) = _
    rw [← PMF.map_comp]
    change (J i).map Prod.fst = _
    rw [pair_law, fair_first]
  have hb : Function.Surjective inputs := by decide
  obtain ⟨⟨u,v⟩, rfl⟩ := hb x
  simp_rw [hbit, PMF.uniformFintype_apply]
  cases u <;> cases v <;>
    norm_num [p, PMF.map_comp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool,
      seed, PMF.uniformFintype_apply, Function.comp_def, graph, inputs, funext_iff, Fin.forall_fin_two,
      Fin.prod_univ_two, ← ENNReal.inv_pow]

private lemma Hbit : shannonEntropy (PMF.uniformFintype Bool) = 1 := by
  simpa using (shannonEntropy_eq_logb_card_iff (PMF.uniformFintype Bool)).2 rfl

private lemma Hpair : shannonEntropy seed = 2 := by
  have h := (shannonEntropy_eq_logb_card_iff seed).2 rfl
  rw [h]
  change Real.logb 2 (↑(Fintype.card (Bool × Bool)) : ℝ) = 2
  rw [show (↑(Fintype.card (Bool × Bool)) : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow]
  norm_num

-- The individual informations vanish, while the tuple reveals exactly one bit.
example : (∀ i, finiteMutualInformation (J i) = 0) ∧ finiteMutualInformation p = 1 ∧
    (∑ i, finiteMutualInformation (J i)) < finiteMutualInformation p := by
  have hi (i : Fin 2) : finiteMutualInformation (J i) = 0 := by
    rw [pair_law, finiteMutualInformation_eq, fair_first, fair_second, Hbit, Hpair]; norm_num
  have hY : p.map Prod.snd = seed.map Prod.snd := by
    change p.map (Prod.snd ∘ fun t ↦ (t.1 (0 : Fin 2), t.2)) = _
    rw [← PMF.map_comp]
    change (J 0).map Prod.snd = _
    rw [pair_law]
  have hX : shannonEntropy (p.map Prod.fst) = shannonEntropy seed := by
    rw [PMF.map_comp]
    exact shannonEntropy_map_of_injective seed inputs (by decide)
  have h := shannonEntropy_map_of_injective seed graph (by decide : Function.Injective graph)
  have hxy : finiteMutualInformation p = 1 := by
    rw [finiteMutualInformation_eq, hX, hY, fair_second, Hbit, h]
    ring
  have bound := (sum_finiteMutualInformation_le_of_independent_inputs p independent_inputs).1
  exact ⟨hi, hxy, lt_of_le_of_ne bound (by simp [hi, hxy])⟩

end InformationTheory.IndependentInputTests
