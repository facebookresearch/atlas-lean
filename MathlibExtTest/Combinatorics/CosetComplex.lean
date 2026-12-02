/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.CosetComplex

namespace MathlibExtTest.Combinatorics.CosetComplex

open MathlibExt.Combinatorics.CosetComplex
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared

private abbrev C₂ := Multiplicative (ZMod 2)
private def flip : C₂ := Multiplicative.ofAdd 1
private def topFamily : Fin 2 → Subgroup C₂ := fun _ ↦ ⊤
private def botFamily : Fin 2 → Subgroup C₂ := fun _ ↦ ⊥

private def edge {K : Fin 2 → Subgroup C₂} (label : (Σ i, C₂ ⧸ K i) ↪ ℕ) (g : C₂) :
    Finset ℕ :=
  {label ⟨0, (g : C₂ ⧸ K 0)⟩, label ⟨1, (g : C₂ ⧸ K 1)⟩}

private theorem mem_edge {K : Fin 2 → Subgroup C₂} (label : (Σ i, C₂ ⧸ K i) ↪ ℕ)
    {g : C₂} {x : ℕ} : x ∈ edge label g ↔ ∃ i, label ⟨i, (g : C₂ ⧸ K i)⟩ = x := by
  simp only [edge, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr hi.symm

private theorem edge_card {K : Fin 2 → Subgroup C₂} (label : (Σ i, C₂ ⧸ K i) ↪ ℕ)
    (g : C₂) : (edge label g).card = 2 := by
  have h : label ⟨0, (g : C₂ ⧸ K 0)⟩ ≠ label ⟨1, (g : C₂ ⧸ K 1)⟩ := fun he ↦
    (by decide : (0 : Fin 2) ≠ 1) (congrArg Sigma.fst (label.injective he))
  simp [edge, h]

private theorem topCoset_eq (i : Fin 2) (g : C₂) :
    (g : C₂ ⧸ topFamily i) = ((1 : C₂) : C₂ ⧸ topFamily i) :=
  QuotientGroup.eq.mpr (by simp [topFamily])

-- Both whole-group subgroups give the same coset set, but the type tags give a single edge
-- with two distinct vertices. Its powerset includes the empty face.
example (label : (Σ i, C₂ ⧸ topFamily i) ↪ ℕ) :
    (cosetComplex topFamily label).val = (edge label 1).powerset := by
  ext s
  simp only [mem_cosetComplex_iff, Finset.mem_powerset, Finset.subset_iff, mem_edge, topCoset_eq]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨1, h⟩⟩

private theorem group_cases (g : C₂) : g = 1 ∨ g = flip :=
  (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) g.toAdd

-- With trivial subgroups, the two group elements give exactly two edges and their subfaces.
example (label : (Σ i, C₂ ⧸ botFamily i) ↪ ℕ) :
    (cosetComplex botFamily label).val = (edge label 1).powerset ∪ (edge label flip).powerset := by
  ext s
  simp only [mem_cosetComplex_iff, Finset.mem_union, Finset.mem_powerset, Finset.subset_iff, mem_edge]
  constructor
  · rintro ⟨g, hg⟩
    rcases group_cases g with rfl | rfl
    · exact Or.inl hg
    · exact Or.inr hg
  · rintro (h | h)
    · exact ⟨1, h⟩
    · exact ⟨flip, h⟩

-- The two edges really are disjoint, not just differently named.
example (label : (Σ i, C₂ ⧸ botFamily i) ↪ ℕ) :
    Disjoint (edge label 1) (edge label flip) := by
  apply Finset.disjoint_left.mpr
  intro x h₁ h₂
  obtain ⟨i, hi⟩ := (mem_edge label).mp h₁
  obtain ⟨j, hj⟩ := (mem_edge label).mp h₂
  have h := label.injective (hi.trans hj.symm)
  exact (by decide : (1 : C₂) ≠ flip) <|
    congrArg (fun v : Σ i, C₂ ⧸ botFamily i ↦ QuotientGroup.quotientEquivSelf C₂ v.2) h

-- Directly check the action on these full faces at each type: multiplication by the
-- nonidentity element swaps the two representatives, hence swaps the two edges.
example (i : Fin 2) :
    flip • ((1 : C₂) : C₂ ⧸ botFamily i) = (flip : C₂ ⧸ botFamily i) ∧
    flip • (flip : C₂ ⧸ botFamily i) = ((1 : C₂) : C₂ ⧸ botFamily i) := by
  simp only [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, true_and]
  exact congrArg (QuotientGroup.mk (s := botFamily i)) (by decide : flip * flip = 1)

-- Shift the labels to leave 0 unused. Check the action returned by the API on the whole edge
-- for the identity coset representatives and on the unused label.
example (label : (Σ i, C₂ ⧸ botFamily i) ↪ ℕ) :
    let positiveLabel := label.trans ⟨Nat.succ, fun _ _ h ↦ Nat.succ.inj h⟩
    ∃ ρ : C₂ →* Equiv.Perm ℕ,
      (∀ a v, ρ a (positiveLabel v) = positiveLabel (a • v)) ∧
      (edge positiveLabel 1).map (ρ flip).toEmbedding = edge positiveLabel flip ∧
      ρ flip 0 = 0 := by
  intro positiveLabel
  obtain ⟨ρ, hlabel, hfixed, -, -⟩ := exists_transitive_action botFamily positiveLabel
  refine ⟨ρ, hlabel, ?_, hfixed flip 0 ?_⟩
  · simp only [edge, Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding, hlabel,
      Sigma.smul_mk, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  · rintro ⟨v, hv⟩
    exact Nat.succ_ne_zero (label v) hv

-- Give each type two consecutive labels, one for each element of its trivial-subgroup quotient.
private def concreteLabel : (Σ i, C₂ ⧸ botFamily i) ↪ ℕ :=
  let cosets : (Σ i, C₂ ⧸ botFamily i) ≃ Fin 2 × Fin 2 :=
    (Equiv.sigmaCongrRight fun _ ↦ QuotientGroup.quotientEquivSelf C₂).trans
      (Equiv.sigmaEquivProd (Fin 2) (Fin 2))
  (cosets.trans finProdFinEquiv).toEmbedding.trans
    ⟨fun i ↦ i.val.succ, fun _ _ h ↦ Fin.ext (Nat.succ.inj h)⟩

-- Extend left multiplication by `flip` by swapping the two labels of each type.
private def extendedFlip : Equiv.Perm ℕ :=
  Equiv.swap (concreteLabel ⟨0, (1 : C₂)⟩) (concreteLabel ⟨0, flip⟩) *
  Equiv.swap (concreteLabel ⟨1, (1 : C₂)⟩) (concreteLabel ⟨1, flip⟩)

example (v : Σ i, C₂ ⧸ botFamily i) :
    extendedFlip (concreteLabel v) = concreteLabel (flip • v) := by
  obtain ⟨i, q⟩ := v
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rcases group_cases g with rfl | rfl <;> fin_cases i <;> decide +kernel

example (n : ℕ) (hn : n ∉ Set.range concreteLabel) : extendedFlip n = n := by
  have different (i : Fin 2) (g : C₂) : n ≠ concreteLabel ⟨i, (g : C₂ ⧸ botFamily i)⟩ :=
    fun h ↦ hn ⟨_, h.symm⟩
  simp only [extendedFlip, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (different _ _)
    (different _ _)]

-- Compute the map of the entire identity edge and the fixed label independently of the API.
example :
    edge concreteLabel 1 = {1, 3} ∧
    edge concreteLabel flip = {2, 4} ∧
    (edge concreteLabel 1).map extendedFlip.toEmbedding = edge concreteLabel flip ∧
    extendedFlip 0 = 0 := by
  decide +kernel

example : 0 ∉ Set.range concreteLabel := by
  rintro ⟨v, hv⟩
  exact Nat.succ_ne_zero _ hv

private abbrev Klein := C₂ × C₂
private def xCoord : Klein →* C₂ := MonoidHom.fst C₂ C₂
private def yCoord : Klein →* C₂ := MonoidHom.snd C₂ C₂
private def xyCoord : Klein →* C₂ where
  toFun g := g.1 * g.2
  map_one' := one_mul _
  map_mul' g h := mul_mul_mul_comm g.1 h.1 g.2 h.2

private def lines : Fin 3 → Subgroup Klein := ![xCoord.ker, yCoord.ker, xyCoord.ker]

-- Three affine lines in the four-element group meet in pairs, but not all together:
-- their equations are x = 1, y = 1, and xy = flip. Check this independently in the group.
example :
    (∃ g : Klein, g.1 = 1 ∧ g.2 = 1) ∧
    (∃ g : Klein, g.1 = 1 ∧ g.1 * g.2 = flip) ∧
    (∃ g : Klein, g.2 = 1 ∧ g.1 * g.2 = flip) ∧
    ¬ (∃ g : Klein, g.1 = 1 ∧ g.2 = 1 ∧ g.1 * g.2 = flip) := by
  decide

-- In particular the complex is not automatically the clique complex of its edge graph.
example (label : (Σ i, Klein ⧸ lines i) ↪ ℕ) :
    {label ⟨0, ((1 : Klein) : Klein ⧸ lines 0)⟩,
      label ⟨1, ((1 : Klein) : Klein ⧸ lines 1)⟩,
      label ⟨2, (((flip, 1) : Klein) : Klein ⧸ lines 2)⟩} ∉ (cosetComplex lines label).val := by
  rw [mem_cosetComplex_iff]
  rintro ⟨g, hg⟩
  have sameCoset {i : Fin 3} {r : Klein} (h : ∃ j, label ⟨j, (g : Klein ⧸ lines j)⟩ =
      label ⟨i, (r : Klein ⧸ lines i)⟩) : (r : Klein ⧸ lines i) = g := by
    obtain ⟨j, hj⟩ := h
    have he := label.injective hj
    have hi : j = i := congrArg Sigma.fst he
    subst j
    exact (eq_of_heq (Sigma.mk.inj he).2).symm
  have hx := QuotientGroup.eq.mp (sameCoset (hg (label ⟨0, ((1 : Klein) : Klein ⧸ lines 0)⟩)
    (by simp)))
  have hy := QuotientGroup.eq.mp (sameCoset (hg (label ⟨1, ((1 : Klein) : Klein ⧸ lines 1)⟩)
    (by simp)))
  have hz := QuotientGroup.eq.mp (sameCoset (hg (label ⟨2, (((flip, 1) : Klein) : Klein ⧸ lines 2)⟩)
    (by simp)))
  change (1 : C₂)⁻¹ * g.1 = 1 at hx
  change (1 : C₂)⁻¹ * g.2 = 1 at hy
  have px : g.1 = 1 := by simpa using hx
  have py : g.2 = 1 := by simpa using hy
  have pg : g = 1 := Prod.ext px py
  rw [pg] at hz
  exact (by decide : flip⁻¹ * 1 * (1⁻¹ * 1 : C₂) ≠ 1) hz

-- Client: the labelled output is an input to the existing rational-homology API,
-- with its associated simplicial-complex certificate.
example (label : (Σ i, C₂ ⧸ botFamily i) ↪ ℕ) :
    ∃ C : Finset (Finset ℕ), IsSimplicialComplex C ∧ ∃ s ∈ C, s.card = 2 := by
  let X := cosetComplex botFamily label
  exact ⟨X.val, X.property, edge label 1, (mem_cosetComplex_iff botFamily label).mpr
    ⟨1, fun _ hx ↦ (mem_edge label).mp hx⟩, edge_card label 1⟩

end MathlibExtTest.Combinatorics.CosetComplex
