/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.SelectionScan.ISAFE
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Tests for the iSAFE score

The region has two haplotypes, `11` and `01`, at two sites. Inserting site `0` into the window
`{1}` gives back the whole sample, in which the SAFE score of site `0` is `1/5`. With the single
window `{1}` and the selected set `{0}`, that window has weight `1` and site `0` has iSAFE score
`1/5`.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open Domains.Biology.PopulationGenetics.SelectionScan.SAFE
open Domains.Biology.PopulationGenetics.SelectionScan.ISAFE

namespace DomainsTest.Biology.PopulationGenetics.SelectionScan.ISAFE

/-- The rows `11, 01`: the first site segregates, the second is fixed for the derived allele. -/
def region (r j : Fin 2) : Bool := decide (j = 1 ∨ r = 0)

theorem insert_zero_one : insert (0 : Fin 2) ({1} : Finset (Fin 2)) = univ := by decide

/-- The SAFE score of the first site in the whole sample is `1/5`: HAF values `3, 2`, carriers
holding one of the two distinct values (`κ = 1/2`) and three fifths of the HAF mass
(`φ = 3/5`), at frequency `1/2`. -/
theorem score_region : score? region 0 = some (1 / 5) := by
  have hcount : derivedCount region 0 = 1 := by decide
  have hclasses : ((Cslib.Bioinformatics.PopulationGenetics.HudsonKaplan.carriers region 0
    true).image (haf region)).card = 1 := by decide
  have hall : (univ.image (haf region)).card = 2 := by decide
  have hmass : hafMass region
    (Cslib.Bioinformatics.PopulationGenetics.HudsonKaplan.carriers region 0 true) = 3 := by decide
  have htotal : hafMass region univ = 5 := by decide
  have hf : frequency region 0 = 1 / 2 := by norm_num [frequency, hcount]
  have hk : kappa region 0 = 1 / 2 := by norm_num [kappa, hclasses, hall]
  have hp : phi region 0 = 3 / 5 := by norm_num [phi, hmass, htotal]
  norm_num [score?, hcount, hf, hk, hp, Real.sqrt_div]

theorem score?_windowMatrix_congr {T T' : Finset (Fin 2)} (hT : T = T') {e : Fin 2}
    (h : e ∈ T) (h' : e ∈ T') : score? (windowMatrix region T) (focalIndex T h) =
      score? (windowMatrix region T') (focalIndex T' h') := by
  subst hT
  rfl

theorem card_univ_two : (univ : Finset (Fin 2)).card = 2 := rfl

/-- On the full set of sites, the columns are the sites in order. -/
theorem orderEmbOfFin_univ :
    Fin.cast card_univ_two = ⇑((univ : Finset (Fin 2)).orderEmbOfFin rfl) :=
  orderEmbOfFin_unique rfl (fun x => mem_univ x) (fun _ _ hab => hab)

theorem windowMatrix_univ : windowMatrix region univ = region := by
  funext r j
  simp only [windowMatrix, ← orderEmbOfFin_univ]
  rfl

theorem focalIndex_univ_zero :
    focalIndex (univ : Finset (Fin 2)) (mem_univ 0) = Fin.cast card_univ_two.symm 0 := by
  unfold focalIndex
  rw [OrderIso.symm_apply_eq]
  ext
  rw [coe_orderIsoOfFin_apply, ← orderEmbOfFin_univ]
  rfl

/-- Inserting the first site into the window `{1}` gives the whole sample, where its SAFE score is
`1/5`. -/
theorem insertedScore_region : insertedScore region {1} 0 = some (1 / 5) := by
  unfold insertedScore
  rw [score?_windowMatrix_congr insert_zero_one _ (mem_univ 0), windowMatrix_univ,
    focalIndex_univ_zero]
  exact score_region

/-- So `Ψ_{0,{1}} = 1/5`. -/
theorem psi_region : psi region {1} 0 = 1 / 5 := by
  rw [psi, insertedScore_region]
  norm_num

/-- With the single window `{1}` and the selected set `{0}`, the window has weight `1` and the
first site has iSAFE score `1/5`. -/
example : windowWeight region {{1}} {0} {1} = 1 ∧ isafe region {{1}} {0} 0 = 1 / 5 := by
  have hw : windowWeight region {{1}} {0} {1} = 1 := by
    rw [windowWeight, sum_singleton, sum_singleton, sum_singleton, psi_region]
    norm_num
  refine ⟨hw, ?_⟩
  rw [isafe, sum_singleton, hw, psi_region, mul_one]

/-- The weights sum to one and the scores are nonnegative and bounded by `Ψ`, for any region. -/
example {n S : ℕ} (R : Fin n → Fin S → Bool) (W : Finset (Finset (Fin S))) (S₁ : Finset (Fin S))
    (h : 0 < ∑ w ∈ W, ∑ e ∈ S₁, psi R w e) (e : Fin S) :
    ∑ w ∈ W, windowWeight R W S₁ w = 1 ∧ 0 ≤ isafe R W S₁ e := by
  exact ⟨sum_windowWeight R W S₁ h, (isafe_nonneg_and_le R W S₁).2.1 e⟩

/-- A site of the window is scored in the window itself. -/
example : insertedScore region univ 0 = some (1 / 5) := by
  rw [insertedScore_of_mem region (mem_univ 0), windowMatrix_univ, focalIndex_univ_zero]
  exact score_region

/-- The outgroup rule at the source's cutoff: a mutation at frequency `0.95` in the target
population and `0.1` in the only non-target population has `MDDAF = 0.85 > 0.78`. -/
example : UsesOutgroup (78 / 100) (95 / 100) (fun _ : Unit => (1 / 10 : ℝ)) := by
  refine ⟨by norm_num, ?_⟩
  simp only [mddaf, univ_unique, inf'_singleton]
  norm_num

/-- Nine target haplotypes and one outgroup haplotype: the outgroup is a tenth of the sample. -/
example : IsOutgroupSupplement 9 1 := by
  norm_num [IsOutgroupSupplement]

end DomainsTest.Biology.PopulationGenetics.SelectionScan.ISAFE
