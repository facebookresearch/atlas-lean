/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.MechanismDesign.MechanismsWithEvidence
import Mathlib.Tactic

/-!
# Tests for mechanisms with evidence and the cutoffs for Dye evidence

* Dye evidence built from a set of types without evidence satisfies the conditions on evidence.
* With one agent, three equally likely types with weights `0`, `3` and `6`, and only the first type
  without evidence, the cutoff `v^*` is `0`, it is the only cutoff, and with type-independent
  utility the cutoff of the combined family is the same.
* With two types, both with evidence, the first positive with weight `10` and the second negative
  with weight `0`, the combined family has the two cutoffs `0` and `10`: its cutoff is unique only
  when some type has no evidence.
* Under simple type dependence with a negative intensity, the signed utility reverses the ranking of
  the utility `u_i`.
-/

namespace DomainsTest.Economics.MechanismDesign.MechanismsWithEvidence

open Finset Set
open Domains.Economics.MechanismDesign.MechanismsWithEvidence

/-! ### Dye evidence from a set of types without evidence -/

section Dye

variable {S : Type*} (N : S → Prop) [DecidablePred N]

-- Types in `N` can prove only the set of all types; the others can also prove their type.
def dyeE (t : S) : Set (Set S) := if N t then {Set.univ} else {{t}, Set.univ}

theorem univ_mem_dyeE (t : S) : Set.univ ∈ dyeE N t := by
  unfold dyeE; split_ifs <;> simp

theorem dyeE_mem_iff (s t : S) (e : Set S) (he : e ∈ dyeE N s) : t ∈ e ↔ e ∈ dyeE N t := by
  unfold dyeE at he
  split_ifs at he with hs
  · rw [Set.mem_singleton_iff] at he
    subst he
    simp [univ_mem_dyeE]
  · rcases he with rfl | rfl
    · constructor
      · rintro rfl
        unfold dyeE
        simp [hs]
      · intro h
        unfold dyeE at h
        split_ifs at h with ht
        · rw [Set.mem_singleton_iff] at h
          rw [h]; trivial
        · rcases h with h | h
          · rw [Set.singleton_eq_singleton_iff.1 h]; rfl
          · rw [h]; trivial
    · simp [univ_mem_dyeE]

theorem dyeE_normal (t : S) : ⋂₀ dyeE N t ∈ dyeE N t := by
  unfold dyeE
  split_ifs <;> simp

theorem dyeE_eq_univ_iff (t : S) : dyeE N t = {Set.univ} ↔ N t ∨ ({t} : Set S) = Set.univ := by
  unfold dyeE
  split_ifs with ht
  · simp [ht]
  · simp only [ht, false_or]
    constructor
    · intro h
      have : ({t} : Set S) ∈ ({{t}, Set.univ} : Set (Set S)) := by simp
      rw [h] at this
      exact this
    · intro h
      rw [h, Set.pair_eq_singleton]

end Dye

/-! ### Three types, one without evidence -/

-- One agent with three equally likely types of weights `0`, `3` and `6`, the first without
-- evidence, and type-independent utility.
noncomputable def modelA : Environment Unit Bool (fun _ => Fin 3) where
  ρ _ _ := 1 / 3
  ρ_pos _ _ := by norm_num
  sum_ρ _ := by simp
  ubar _ a _ := if a then 1 else 0
  u₀ _ := 0
  vbar _ := ![0, 3, 6]
  E _ := dyeE (fun t : Fin 3 => t = 0)
  E_nonempty _ t := ⟨_, univ_mem_dyeE (fun t : Fin 3 => t = 0) t⟩
  mem_iff _ := dyeE_mem_iff (fun t : Fin 3 => t = 0)
  normal _ := dyeE_normal (fun t : Fin 3 => t = 0)

-- The intensities `1`.
def betaA : Unit → Fin 3 → ℝ := fun _ _ => 1

theorem noEvidenceTypes_modelA : modelA.noEvidenceTypes () = {0} := by
  ext t
  change dyeE (fun t : Fin 3 => t = 0) t = {Set.univ} ↔ t ∈ ({0} : Set (Fin 3))
  rw [dyeE_eq_univ_iff, Set.mem_singleton_iff]
  refine ⟨fun h => h.resolve_right fun h' => ?_, Or.inl⟩
  have : (if t = 0 then (1 : Fin 3) else 0) ∈ ({t} : Set (Fin 3)) := by rw [h']; trivial
  rw [Set.mem_singleton_iff] at this
  split_ifs at this with ht <;> simp_all

theorem rho_modelA (t : Fin 3) : modelA.ρ () t = 1 / 3 := rfl

theorem weight_modelA (t : Fin 3) : modelA.weight betaA () t = ![0, 3, 6] t := by
  simp [Environment.weight, betaA, modelA]

-- The cutoff `v^*` is `0`.
theorem isCutoff_modelA :
    IsCutoff (modelA.ρ ()) (modelA.weight betaA ())
      (fun c => modelA.noEvidenceTypes () ∪ {t | modelA.weight betaA () t ≤ c}) 0 := by
  have hset : modelA.noEvidenceTypes () ∪ {t | modelA.weight betaA () t ≤ 0} = {0} := by
    ext t
    rw [noEvidenceTypes_modelA]
    fin_cases t <;> simp [weight_modelA]
  refine ⟨by beta_reduce; rw [hset]; exact Set.singleton_nonempty 0, ?_⟩
  simp only [hset]
  simp [Set.indicator, weight_modelA, rho_modelA]

-- `0` is the only cutoff, so `3` is not one.
example : ¬ IsCutoff (modelA.ρ ()) (modelA.weight betaA ())
    (fun c => modelA.noEvidenceTypes () ∪ {t | modelA.weight betaA () t ≤ c}) 3 := by
  intro h
  obtain ⟨c, -, huniq⟩ := (modelA.exists_unique_cutoffs betaA ()).1
  have h0 := huniq 0 isCutoff_modelA
  have h3 := huniq 3 h
  linarith

-- With type-independent utility, `0` is also the cutoff of the combined family.
example : IsCutoff (modelA.ρ ()) (modelA.weight betaA ())
    (fun c => modelA.noEvidenceTypes () ∪
      {t | t ∈ negTypes betaA () \ modelA.noEvidenceTypes () ∧ c ≤ modelA.weight betaA () t} ∪
      {t | t ∈ posTypes betaA () \ modelA.noEvidenceTypes () ∧ modelA.weight betaA () t ≤ c})
    0 := by
  have hind : IsTypeIndependent betaA := fun _ => by
    ext t; simp [negTypes, posTypes, betaA]
  exact ((modelA.exists_unique_cutoffs betaA ()).2.2.2.2 hind 0).2 isCutoff_modelA

/-! ### Two types with evidence -/

-- One agent with two equally likely types, both with evidence; the first has intensity `1` and
-- weight `10`, the second intensity `-1` and weight `0`.
noncomputable def modelB : Environment Unit Bool (fun _ => Fin 2) where
  ρ _ _ := 1 / 2
  ρ_pos _ _ := by norm_num
  sum_ρ _ := by simp
  ubar _ a t := (if a then 1 else 0) * ![1, -1] t
  u₀ _ := 0
  vbar _ := ![10, 0]
  E _ := dyeE (fun _ : Fin 2 => False)
  E_nonempty _ t := ⟨_, univ_mem_dyeE (fun _ : Fin 2 => False) t⟩
  mem_iff _ := dyeE_mem_iff (fun _ : Fin 2 => False)
  normal _ := dyeE_normal (fun _ : Fin 2 => False)

-- The intensities `1` and `-1`.
def betaB : Unit → Fin 2 → ℝ := fun _ => ![1, -1]

theorem noEvidenceTypes_modelB : modelB.noEvidenceTypes () = ∅ := by
  ext t
  change dyeE (fun _ : Fin 2 => False) t = {Set.univ} ↔ t ∈ (∅ : Set (Fin 2))
  rw [dyeE_eq_univ_iff]
  simp only [false_or, Set.mem_empty_iff_false, iff_false]
  intro h'
  have : (if t = 0 then (1 : Fin 2) else 0) ∈ ({t} : Set (Fin 2)) := by rw [h']; trivial
  rw [Set.mem_singleton_iff] at this
  split_ifs at this with ht <;> simp_all

theorem rho_modelB (t : Fin 2) : modelB.ρ () t = 1 / 2 := rfl

theorem weight_modelB (t : Fin 2) : modelB.weight betaB () t = ![10, 0] t := by
  fin_cases t <;> simp [Environment.weight, betaB, modelB]

-- The combined family `{t ∈ T^- | c ≤ v t} ∪ {t ∈ T^+ | v t ≤ c}`.
noncomputable def familyB (c : ℝ) : Set (Fin 2) :=
  modelB.noEvidenceTypes () ∪
    {t | t ∈ negTypes betaB () \ modelB.noEvidenceTypes () ∧ c ≤ modelB.weight betaB () t} ∪
    {t | t ∈ posTypes betaB () \ modelB.noEvidenceTypes () ∧ modelB.weight betaB () t ≤ c}

theorem familyB_zero : familyB 0 = {1} := by
  ext t
  fin_cases t <;>
    simp [familyB, noEvidenceTypes_modelB, negTypes, posTypes, betaB, weight_modelB]

theorem familyB_ten : familyB 10 = {0} := by
  ext t
  fin_cases t <;>
    simp [familyB, noEvidenceTypes_modelB, negTypes, posTypes, betaB, weight_modelB]

-- Without types lacking evidence, the combined family has two cutoffs, `0` and `10`.
example : IsCutoff (modelB.ρ ()) (modelB.weight betaB ()) familyB 0 ∧
    IsCutoff (modelB.ρ ()) (modelB.weight betaB ()) familyB 10 := by
  refine ⟨⟨by rw [familyB_zero]; exact Set.singleton_nonempty _, ?_⟩,
    ⟨by rw [familyB_ten]; exact Set.singleton_nonempty _, ?_⟩⟩
  · rw [familyB_zero]
    simp [Set.indicator, weight_modelB, rho_modelB]
  · rw [familyB_ten]
    simp [Set.indicator, weight_modelB, rho_modelB]
    norm_num

/-! ### Signed utilities -/

-- Under simple type dependence, a type with intensity `-1` prefers the lottery on `false`, as its
-- signed utility says.
example : modelB.HasSimpleTypeDependence (fun _ a => if a then 1 else 0) betaB := by
  refine ⟨fun _ t => ?_, fun _ _ _ => rfl⟩
  fin_cases t <;> simp [betaB]

example (p q : Bool → ℝ) :
    ∑ a, p a * modelB.ubar () a 1 ≤ ∑ a, q a * modelB.ubar () a 1 ↔
      ∑ a, p a * signedUtility (fun _ a => if a then (1 : ℝ) else 0) betaB () a 1 ≤
        ∑ a, q a * signedUtility (fun _ a => if a then (1 : ℝ) else 0) betaB () a 1 :=
  modelB.preferences_iff_signedUtility ⟨fun _ t => by fin_cases t <;> simp, fun _ _ _ => rfl⟩ () 1
    p q

example : signedUtility (fun _ a => if a then (1 : ℝ) else 0) betaB () true 1 = -1 := by
  simp [signedUtility, betaB]

-- The principal's utility from `true` at the profile of the first type is `10`.
example : modelB.principalUtility true (fun _ => 0) = 10 := by
  rw [modelB.principalUtility_eq (u := fun _ a => if a then (1 : ℝ) else 0) (β := betaB)
    ⟨fun _ t => by fin_cases t <;> simp [betaB], fun _ _ _ => rfl⟩]
  have hu₀ : modelB.u₀ true = 0 := rfl
  simp [weight_modelB, hu₀]

end DomainsTest.Economics.MechanismDesign.MechanismsWithEvidence
