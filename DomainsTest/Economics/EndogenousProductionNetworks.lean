/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.EndogenousProductionNetworks

@[expose] public section

/-! Tests for `Domains.Economics.EndogenousProductionNetworks`: the unit cost of a one-industry
economy whose output equals its labor, and equilibria of that economy without distortions and with
a distortion whose revenue is partly rebated. -/

namespace DomainsTest.Economics.EndogenousProductionNetworks

open Domains.Economics.EndogenousProductionNetworks Economy

/-- One industry, no productivity coordinates, output equal to labor, utility equal to
consumption, distortion `μ` and rebate fraction `r`. -/
noncomputable def laborOnly (μ r : ℝ) (hμ : 0 ≤ μ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    Economy 1 0 where
  F _ _ _ L _ := L
  A _ _ := fun k => k.elim0
  u C := C 0
  μ _ := μ
  rebate _ := r
  μ_nonneg _ := hμ
  rebate_mem _ := hr

/-- With output equal to labor, every supplier set has unit cost `1` at positive prices. -/
theorem laborOnly_unitCost (μ r : ℝ) (hμ : 0 ≤ μ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (T : Finset (Fin 1)) (a : Fin 0 → ℝ) (P : Fin 1 → ℝ) (hP : ∀ j, 0 < P j) :
    (laborOnly μ r hμ hr).unitCost 0 T a P = 1 := by
  refine IsLeast.csInf_eq
    ⟨⟨1, 0, ⟨zero_le_one, fun _ => le_rfl, fun _ _ => rfl⟩, rfl, by simp⟩, ?_⟩
  rintro c ⟨L, X, ⟨hL, hX, -⟩, h1, rfl⟩
  change L = 1 at h1
  subst h1
  have : 0 ≤ ∑ j ∈ T, P j * X j := Finset.sum_nonneg fun j _ => mul_nonneg (hP j).le (hX j)
  linarith

/-- Without distortions, the labor-only economy has the equilibrium with price `1`, no suppliers,
consumption `1`, labor `1`, no intermediate inputs and output `1`. -/
example : (laborOnly 0 0 le_rfl ⟨le_rfl, zero_le_one⟩).IsEquilibrium 1 (fun _ => ∅) 1 1 0 1 where
  price_pos _ := one_pos
  contestability i := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [laborOnly_unitCost _ _ _ _ _ _ 1 fun _ => one_pos]
    simp [laborOnly]
  consumer := by
    refine ⟨⟨fun _ => zero_le_one, by simp [laborOnly]⟩, fun C' hC' => ?_⟩
    obtain ⟨-, hC'⟩ := hC'
    simpa [laborOnly, dotProduct] using hC'
  inputBundle _ := ⟨zero_le_one, fun _ => le_rfl, fun _ _ => rfl⟩
  costMin i L' X' _ hF := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change L' = 1 at hF
    simp [hF]
  supplierChoice i T := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [laborOnly_unitCost _ _ _ _ _ _ 1 fun _ => one_pos,
      laborOnly_unitCost _ _ _ _ _ _ 1 fun _ => one_pos]
  goodsClearing i := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [laborOnly]
  output _ := rfl
  laborClearing := by simp

/-- With distortion `μ = 1` and rebate fraction `1 / 2`, the price is `2`, the rebated revenue is
`1 / 2`, a quarter of the output is lost, and the household consumes `3 / 4`. -/
example :
    (laborOnly 1 (1 / 2) zero_le_one ⟨by norm_num, by norm_num⟩).IsEquilibrium
      (fun _ => 2) (fun _ => ∅) (fun _ => 3 / 4) 1 0 1 where
  price_pos _ := two_pos
  contestability i := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [laborOnly_unitCost _ _ _ _ _ _ _ fun _ => two_pos]
    simp [laborOnly]
    norm_num
  consumer := by
    refine ⟨⟨fun _ => by norm_num, ?_⟩, fun C' hC' => ?_⟩
    · simp [laborOnly, dotProduct]
      norm_num
    · obtain ⟨-, hC'⟩ := hC'
      simp [laborOnly, dotProduct] at hC' ⊢
      norm_num at hC' ⊢
      linarith
  inputBundle _ := ⟨zero_le_one, fun _ => le_rfl, fun _ _ => rfl⟩
  costMin i L' X' _ hF := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change L' = 1 at hF
    simp [hF]
  supplierChoice i T := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [laborOnly_unitCost _ _ _ _ _ _ _ fun _ => two_pos,
      laborOnly_unitCost _ _ _ _ _ _ _ fun _ => two_pos]
  goodsClearing i := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [laborOnly]
    norm_num
  output _ := rfl
  laborClearing := by simp

end DomainsTest.Economics.EndogenousProductionNetworks
