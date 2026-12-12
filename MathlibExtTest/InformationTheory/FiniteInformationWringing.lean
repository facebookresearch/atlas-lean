/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FiniteInformationWringing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

open Finset Real
open scoped BigOperators
open MathlibExt.InformationTheory.Shearer
  (shearerMarginalEntropy shearerMarginalEntropy_empty
   shearerMarginalEntropy_univ shearerFullEntropy)

example :
    let μ : (Fin 1 → Bool) → ℝ := fun _ => 1/2
    let H := shearerMarginalEntropy μ
    let u : Fin 3 → Fin 1 := fun _ => 0
    ∃ S : Finset (Fin 3), S.card = 1 ∧
      H (S.image u ∪ {0}) - H (S.image u) ≤ (2/3)*log 2 := by
  classical
  let μ : (Fin 1 → Bool) → ℝ := fun _ => 1/2
  let H := shearerMarginalEntropy μ
  let u : Fin 3 → Fin 1 := fun _ => 0
  let δ : ℝ := (2/3) * log 2
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hd : 0 < δ := mul_pos (by norm_num) hlog
  have h₁ : ∑ x, μ x = 1 := by norm_num [μ, Fintype.card_fun]
  have hzero : H ∅ = 0 := shearerMarginalEntropy_empty μ h₁
  have hu : (univ : Finset (Fin 3)).image u = {0} := by decide
  have hsingle : H ({0} : Finset (Fin 1)) = log 2 := by
    have hall : ({0} : Finset (Fin 1)) = univ := by decide
    change shearerMarginalEntropy μ {0} = _
    rw [hall, shearerMarginalEntropy_univ]
    norm_num [shearerFullEntropy, μ, Fintype.card_fun, Real.log_div]; ring
  obtain ⟨S, hsize, hres⟩ := InformationTheory.finite_information_wringing
    μ (fun _ => by norm_num [μ]) h₁ u u δ hd
  change δ*(S.card : ℝ) ≤ H (univ.image u) + H (univ.image u) -
    H (univ.image u ∪ univ.image u) at hsize
  rw [hu, Finset.union_self, hsingle] at hsize
  let C := S.image u
  have hi := hres (0 : Fin 3)
  change H ((C ∪ C) ∪ {0}) + H ((C ∪ C) ∪ {0}) -
    H (((C ∪ C) ∪ {0}) ∪ {0}) - H (C ∪ C) ≤ δ at hi
  have hc : (C ∪ {0}) ∪ {0} = C ∪ {0} := by rw [Finset.union_assoc, Finset.union_self]
  simp only [Finset.union_self, hc] at hi
  have hremain : H (C ∪ {0}) - H C ≤ δ := by linarith only [hi]
  have hne : S ≠ ∅ := by
    intro he
    have hempty : C = ∅ := by simp [C, he]
    rw [hempty, Finset.empty_union, hsingle, hzero] at hremain
    dsimp only [δ] at hremain
    linarith only [hremain, hlog]
  have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  have hlt : S.card < 2 := by
    by_contra! hge
    have hc' : (2:ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hge
    have hm := mul_le_mul_of_nonneg_left hc' hd.le
    dsimp only [δ] at hm hsize
    nlinarith only [hm, hsize, hlog]
  exact ⟨S, by omega, hremain⟩
