/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Group.Prod
import MathlibExt.GroupTheory.AdmissibleSubgroup

/-! # Tests for admissible subgroups -/

open scoped Pointwise

section Operators

variable {A G : Type*} [Group A] [Group G] [MulDistribMulAction A G]

-- Forward closure gives pointwise invariance of the whole group.
example (a : A) : a • (⊤ : Subgroup G) = ⊤ := by
  have h : (⊤ : Subgroup G).IsAdmissible A :=
    (Subgroup.isAdmissible_iff_smul_mem A _).mpr fun _ _ _ => Subgroup.mem_top _
  exact (Subgroup.isAdmissible_iff_pointwise_smul_eq A _).mp h a

end Operators

section Product

variable {G : Type*} [Group G]

-- Transport normality of the first factor to membership reflection under conjugation.
example (a : ConjAct (G × G)) (x : G × G)
    (hx : a • x ∈ (⊤ : Subgroup G).prod (⊥ : Subgroup G)) :
    x ∈ (⊤ : Subgroup G).prod (⊥ : Subgroup G) := by
  have h := (Subgroup.isAdmissible_conjAct_iff_normal
    ((⊤ : Subgroup G).prod (⊥ : Subgroup G))).mpr inferInstance
  exact (h a x).mpr hx

-- The swap sends a nonidentity element of the first factor out of that subgroup.
example [Nontrivial G] :
    ¬ ((⊤ : Subgroup G).prod (⊥ : Subgroup G)).IsAdmissible (MulAut (G × G)) ∧
      ¬ ((⊤ : Subgroup G).prod (⊥ : Subgroup G)).Characteristic := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let H := (⊤ : Subgroup G).prod (⊥ : Subgroup G)
  let swap : MulAut (G × G) := MulEquiv.prodComm
  have hmem : (g, (1 : G)) ∈ H :=
    Subgroup.mem_prod.mpr ⟨Subgroup.mem_top _, (⊥ : Subgroup G).one_mem⟩
  have hswap : swap • (g, (1 : G)) ∉ H := by
    intro hs
    have hs' : ((1 : G), g) ∈ H := by
      simpa only [swap, MulAut.smul_def, MulEquiv.coe_prodComm, Prod.swap] using hs
    have hgBot : g ∈ (⊥ : Subgroup G) := (Subgroup.mem_prod.mp hs').2
    exact hg (Subgroup.mem_bot.mp hgBot)
  have hnot : ¬ H.IsAdmissible (MulAut (G × G)) := by
    intro h
    exact hswap ((h swap (g, 1)).mp hmem)
  exact ⟨hnot, fun h => hnot ((Subgroup.isAdmissible_mulAut_iff_characteristic H).mpr h)⟩

end Product
