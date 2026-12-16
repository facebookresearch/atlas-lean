/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.CNF.QBFExpansion

open Cslib.Logic.LegacyPL.QBFExpansion

private def F : Formula where
  quantifiers := [(false, 0), (true, 1), (false, 2), (true, 3)]
  matrix := [[(0, true), (1, true)], [(1, false)]]
  distinct := by decide
  closed := by
    intro C hC l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨false, by decide⟩
      · exact ⟨true, by decide⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst l
      exact ⟨true, by decide⟩

local notation "a₀" => ({(0, Value.bit false)} : Annotation)
local notation "a₁" => ({(0, Value.bit true)} : Annotation)
local notation "a⋆" => ({(0, Value.star)} : Annotation)
local notation "τ₀" => ({(0, Value.bit false), (2, Value.bit false)} : Annotation)
local notation "x₊" => AnnotatedLiteral.mk (1, true)
local notation "x₋" => AnnotatedLiteral.mk (1, false)
local notation "y₊" => AnnotatedLiteral.mk (3, true)

-- Universal expansion requires a complete assignment, discards a true universal clause,
-- and drops annotations on later universals.
example : ¬ F.CompleteAssignment a₀ := by decide
example : ¬ F.FalsifiesUniversals [(0, true), (1, true)] a₁ := by decide
example : axiomClause F [(0, true), (1, true)] τ₀ = {x₊ a₀} := by decide

example : Refutable .forallExpRes F := by
  change Derives .forallExpRes F ∅
  have hp := Derives.expansionAx (Φ := F) (C := [(0, true), (1, true)]) (τ := τ₀)
    rfl (by decide) (by decide) (by decide)
  have hn := Derives.expansionAx (Φ := F) (C := [(1, false)]) (τ := τ₀)
    rfl (by decide) (by decide) (by decide)
  exact Derives.resolve (x := 1) (τ := a₀) (by decide) hp hn (by decide) (by decide)

-- IR must instantiate the negative pivot, which had an empty annotation at its axiom.
example : Refutable .irCalc F := by
  change Derives .irCalc F ∅
  have hp := Derives.irAx (k := .irCalc) (Φ := F) (C := [(0, true), (1, true)])
    (by decide) (by decide) (by decide)
  have hn := Derives.irAx (k := .irCalc) (Φ := F) (C := [(1, false)])
    (by decide) (by decide) (by decide)
  have hn' := Derives.inst (τ := a₀) (by decide) hn (by decide)
  exact Derives.resolve (x := 1) (τ := a₀) (by decide) hp hn' (by decide) (by decide)

-- IRM can resolve the same two axioms without first matching the annotation domains.
example : Refutable .irmCalc F := by
  change Derives .irmCalc F ∅
  have hp := Derives.irAx (k := .irmCalc) (Φ := F) (C := [(0, true), (1, true)])
    (by decide) (by decide) (by decide)
  have hn := Derives.irAx (k := .irmCalc) (Φ := F) (C := [(1, false)])
    (by decide) (by decide) (by decide)
  exact Derives.resolveIRM (x := 1) (σ := a₀) (τ := ∅) rfl hp hn
    (by decide) (by decide) (by decide)

-- Completion is left-biased. Stars cannot be submitted to the explicit instantiation rule.
example : instantiate F a₁ {x₊ a₀} = {x₊ a₀} := by decide
example : ¬ F.BooleanAssignment a⋆ := by decide

-- IRM merges disagreements and rejects a star in the shared part of two pivot annotations.
example : mergeClause {x₊ a₀, x₊ a₁} (x₊ a₀) (x₊ a₁) = {x₊ a⋆} := by decide
example : ¬ Annotation.IRMCompatible a⋆ a⋆ := by decide
example : ¬ Annotation.IRMCompatible a₀ a₁ := by decide
example : Annotation.IRMCompatible a₀ a₀ := by decide
example : Annotation.IRMCompatible a⋆ ∅ := by decide
example : irmResolvent F 1 a⋆ ∅ {x₊ a⋆} {x₋ ∅, y₊ ∅} = {y₊ a⋆} := by decide
