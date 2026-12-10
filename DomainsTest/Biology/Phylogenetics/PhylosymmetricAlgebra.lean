/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.PhylosymmetricAlgebra
import Mathlib.Tactic.NormNum

/-!
# Tests for phylosymmetric algebras

The tree of Figure 1 of Hendriksen and Shore, with leaves `1, …, 5` written `0, …, 4`: the root
has the children `{0, 1}` and `{2, 3, 4}`, and `{2, 3, 4}` has the children `{2}` and `{3, 4}`,
with the rates `α = 1`, `β = 2`, `γ = 3` and `δ = 4`. The main theorems apply to it, and giving
`{0, 1}` and `{3, 4}` one rate breaks closure. The tree of Figure 3, whose phylosymmetric algebra
with two equal rates is the K2P model, stays closed.
-/

open Finset Matrix
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories (children internalNodes)
open Domains.Biology.Phylogenetics.PhylosymmetricAlgebra
open Domains.Biology.PopulationGenetics.Coalescent

namespace DomainsTest.Biology.Phylogenetics.PhylosymmetricAlgebra

/-! ### The tree of Figure 1 -/

/-- The clusters of the tree of Figure 1. -/
def H₀ : Finset (Finset (Fin 5)) :=
  {univ, {0, 1}, {2, 3, 4}, {3, 4}, {0}, {1}, {2}, {3}, {4}}

theorem isHierarchy_H₀ : IsHierarchy univ H₀ := by
  unfold IsHierarchy H₀
  decide

theorem internalNodes_H₀ : internalNodes H₀ = {univ, {0, 1}, {2, 3, 4}, {3, 4}} := by
  decide

/-- The rates of Figure 1: `α = 1` at the root, `β = 2`, `γ = 3` and `δ = 4`. -/
noncomputable def ω₀ (C : Finset (Fin 5)) : ℝ :=
  if C = univ then 1 else if C = {0, 1} then 2 else if C = {2, 3, 4} then 3
    else if C = {3, 4} then 4 else 0

theorem ω₀_univ : ω₀ univ = 1 := ite_eq_left rfl

theorem ω₀_01 : ω₀ {0, 1} = 2 := by
  rw [ω₀, ite_eq_right (by decide), ite_eq_left rfl]

theorem ω₀_234 : ω₀ {2, 3, 4} = 3 := by
  rw [ω₀, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem ω₀_34 : ω₀ {3, 4} = 4 := by
  rw [ω₀, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_left rfl]

theorem injOn_ω₀ : Set.InjOn ω₀ ↑(internalNodes H₀) := by
  rw [internalNodes_H₀]
  intro a ha b hb hab
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (simp only [ω₀_univ, ω₀_01, ω₀_234, ω₀_34] at hab; norm_num at hab)

theorem mem_internalNodes_H₀ {C : Finset (Fin 5)}
    (hC : C ∈ ({univ, {0, 1}, {2, 3, 4}, {3, 4}} : Finset (Finset (Fin 5)))) :
    C ∈ internalNodes H₀ := by
  rwa [internalNodes_H₀]

theorem children_univ :
    ({0, 1} : Finset (Fin 5)) ∈ children H₀ univ ∧
      ({2, 3, 4} : Finset (Fin 5)) ∈ children H₀ univ := by
  simp only [MultifurcatingHistories.mem_children]
  decide

/-- `G_α` joins `0` and `2`, which lie in different children of the root. -/
example : (rateGraph H₀ ω₀ 1).Adj 0 2 := by
  rw [← ω₀_univ]
  exact ((rateGraph_isCompleteMultipartite isHierarchy_H₀ injOn_ω₀
    (mem_internalNodes_H₀ (by decide))).2 0 2).2
      ⟨{0, 1}, children_univ.1, {2, 3, 4}, children_univ.2, by decide, by decide, by decide⟩

/-- Products (1): `δ` lies below the child `{2, 3, 4}` of the root, so `Q_α Q_δ = (3 - 5) Q_δ`. -/
example : rateMatrix H₀ ω₀ 1 * rateMatrix H₀ ω₀ 4 = ((3 : ℝ) - 5) • rateMatrix H₀ ω₀ 4 := by
  have h := (rateMatrix_mul_of_subset_child isHierarchy_H₀ injOn_ω₀
    (mem_internalNodes_H₀ (C := univ) (by decide)) (mem_internalNodes_H₀ (C := {3, 4}) (by decide))
    children_univ.2 (by decide)).1
  have h3 : ({2, 3, 4} : Finset (Fin 5)).card = 3 := by decide
  rwa [ω₀_univ, ω₀_34, h3, card_univ, Fintype.card_fin, Nat.cast_ofNat, Nat.cast_ofNat] at h

/-- Products (2): `β` and `δ` are incomparable, so `Q_β Q_δ = 0`. -/
example : rateMatrix H₀ ω₀ 2 * rateMatrix H₀ ω₀ 4 = 0 := by
  rw [← ω₀_01, ← ω₀_34]
  exact rateMatrix_mul_of_incomparable isHierarchy_H₀ injOn_ω₀
    (mem_internalNodes_H₀ (by decide)) (mem_internalNodes_H₀ (by decide)) (by decide) (by decide)

/-- The phylosymmetric algebra of the tree is a commutative matrix algebra. -/
example {A B : Matrix (Fin 5) (Fin 5) ℝ} (hA : A ∈ phylosymmetricAlgebra H₀ ω₀)
    (hB : B ∈ phylosymmetricAlgebra H₀ ω₀) :
    A * B ∈ phylosymmetricAlgebra H₀ ω₀ ∧ A * B = B * A :=
  mul_mem_phylosymmetricAlgebra isHierarchy_H₀ injOn_ω₀ hA hB

/-- The rate matrix of the model is `∑_α α Q_α`. -/
example : modelRateMatrix H₀ ω₀ = ∑ α ∈ rates H₀ ω₀, α • rateMatrix H₀ ω₀ α :=
  modelRateMatrix_eq_sum isHierarchy_H₀

/-- The transition matrices lie in `I + 𝒬_𝒯`. -/
example (t : ℝ) : NormedSpace.exp (t • modelRateMatrix H₀ ω₀) - 1 ∈ phylosymmetricAlgebra H₀ ω₀ :=
  exp_smul_modelRateMatrix_sub_one_mem isHierarchy_H₀ injOn_ω₀ t

/-- Giving `{3, 4}` the rate of `{0, 1}` breaks closure: they are neither parent and child nor
siblings. -/
example : ¬ ∀ A ∈ phylosymmetricAlgebra H₀ (Function.update ω₀ {3, 4} (ω₀ {0, 1})),
    ∀ B ∈ phylosymmetricAlgebra H₀ (Function.update ω₀ {3, 4} (ω₀ {0, 1})),
      A * B ∈ phylosymmetricAlgebra H₀ (Function.update ω₀ {3, 4} (ω₀ {0, 1})) := by
  rw [mul_mem_phylosymmetricAlgebra_update_iff isHierarchy_H₀ injOn_ω₀
    (mem_internalNodes_H₀ (by decide)) (mem_internalNodes_H₀ (by decide)) (by decide)]
  rintro (h | h | ⟨p, hp, h1, h2, -⟩)
  · exact absurd (MultifurcatingHistories.mem_children.1 h).2.1 (by decide)
  · exact absurd (MultifurcatingHistories.mem_children.1 h).2.1 (by decide)
  · have hp1 := (MultifurcatingHistories.mem_children.1 h1).2.1
    have h2' := MultifurcatingHistories.mem_children.1 h2
    have hpu : p = univ := by
      simp only [H₀, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | rfl
        | exact absurd hp1 (by decide)
    subst hpu
    exact absurd (h2'.2.2 {2, 3, 4} (by decide) (by decide) (by decide)) (by decide)

/-- A tree is determined by its tree-induced graph set. -/
example {H : Finset (Finset (Fin 5))} (hH : IsHierarchy univ H)
    (h : treeInducedGraphSet H = treeInducedGraphSet H₀) : H = H₀ :=
  treeInducedGraphSet_bijOn.injOn hH isHierarchy_H₀ h

/-! ### The tree of Figure 3

The states `A, G, C, T` are `0, 1, 2, 3`; the root has the children `{0, 1}` and `{2, 3}`. -/

/-- The clusters of the tree of Figure 3. -/
def H₁ : Finset (Finset (Fin 4)) := {univ, {0, 1}, {2, 3}, {0}, {1}, {2}, {3}}

theorem isHierarchy_H₁ : IsHierarchy univ H₁ := by
  unfold IsHierarchy H₁
  decide

theorem internalNodes_H₁ : internalNodes H₁ = {univ, {0, 1}, {2, 3}} := by
  decide

/-- Distinct rates on the tree of Figure 3. -/
noncomputable def ω₁ (C : Finset (Fin 4)) : ℝ :=
  if C = univ then 1 else if C = {0, 1} then 2 else if C = {2, 3} then 3 else 0

theorem injOn_ω₁ : Set.InjOn ω₁ ↑(internalNodes H₁) := by
  rw [internalNodes_H₁]
  have h1 : ω₁ univ = 1 := ite_eq_left rfl
  have h2 : ω₁ {0, 1} = 2 := by rw [ω₁, ite_eq_right (by decide), ite_eq_left rfl]
  have h3 : ω₁ {2, 3} = 3 := by
    rw [ω₁, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  intro a ha b hb hab
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first
    | rfl
    | (simp only [h1, h2, h3] at hab; norm_num at hab)

/-- The two cherries are siblings with two leaves each, so giving them one rate keeps the algebra
closed under products (the K2P model). -/
example : ∀ A ∈ phylosymmetricAlgebra H₁ (Function.update ω₁ {2, 3} (ω₁ {0, 1})),
    ∀ B ∈ phylosymmetricAlgebra H₁ (Function.update ω₁ {2, 3} (ω₁ {0, 1})),
      A * B ∈ phylosymmetricAlgebra H₁ (Function.update ω₁ {2, 3} (ω₁ {0, 1})) := by
  have hmem : ∀ C ∈ ({univ, {0, 1}, {2, 3}} : Finset (Finset (Fin 4))),
      C ∈ internalNodes H₁ := fun C hC => by rwa [internalNodes_H₁]
  rw [mul_mem_phylosymmetricAlgebra_update_iff isHierarchy_H₁ injOn_ω₁ (hmem _ (by decide))
    (hmem _ (by decide)) (by decide)]
  refine Or.inr (Or.inr ⟨univ, by decide, ?_, ?_, by decide⟩) <;>
    · rw [MultifurcatingHistories.mem_children]
      decide

end DomainsTest.Biology.Phylogenetics.PhylosymmetricAlgebra
