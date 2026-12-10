/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.TDA.PersistenceIntervalLimit
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

open CategoryTheory Set MathlibExt.Topology.TDA.PersistenceInterval

universe u

-- An interval with no least element, including the entire real index line.
example : ∃ A : Set {r : ℝ // r ∉ (⊥ : LowerSet ℝ) ∧ r ∈ (⊤ : LowerSet ℝ)},
    A.Countable ∧ ∀ t, ∃ s ∈ A, s ≤ t := exists_countable_coinitial ⊥ ⊤

variable {k : Type u} [Field k] (V : ℝ ⥤ ModuleCat.{u} k)
  [∀ t, FiniteDimensional k (V.obj t)] (l u : LowerSet ℝ)
  (s t : {r : ℝ // r ∉ l ∧ r ∈ u}) (hst : s.val ≤ t.val)

-- Evaluating the limit class at s and transporting to t is evaluation at t, on all classes.
example (x : upperLimit V l u ⧸ lowerLimit V l u) :
    gradedEquiv V l u s t hst (.of_wellFoundedLT _)
      (limitGradedEquiv V l u (fun _ ↦ .of_wellFoundedLT _) s x) =
    limitGradedEquiv V l u (fun _ ↦ .of_wellFoundedLT _) t x := by
  obtain ⟨a, rfl⟩ := (lowerLimit V l u).mkQ_surjective x
  simp only [Submodule.mkQ_apply, limitGradedEquiv_mk]
  apply gradedEquiv_mk
  exact a.2.1 (homOfLE hst)
