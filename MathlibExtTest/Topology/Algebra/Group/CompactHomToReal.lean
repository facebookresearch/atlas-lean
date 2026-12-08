/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.Group.CompactHomToReal
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section

/-! Continuous homomorphisms to `ℝ` from the circle, in its additive and multiplicative models. -/

example (f : AddCircle (1 : ℝ) →+ ℝ) (hf : Continuous f) (x : AddCircle (1 : ℝ)) : f x = 0 := by
  rw [AddMonoidHom.eq_zero_of_continuous_of_compactSpace f hf, AddMonoidHom.zero_apply]

example (f : Circle →* Multiplicative ℝ) (hf : Continuous f) (z : Circle) :
    Multiplicative.toAdd (f z) = 0 := by
  rw [MonoidHom.eq_one_of_continuous_of_compactSpace f hf, MonoidHom.one_apply, toAdd_one]

/-! A finite group with the discrete topology is compact. -/

example {G : Type*} [AddGroup G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    (f : G →+ ℝ) : f = 0 :=
  AddMonoidHom.eq_zero_of_continuous_of_compactSpace f continuous_of_discreteTopology

/-! Compactness cannot be dropped: the identity of `ℝ` is continuous and nonzero. -/

example : AddMonoidHom.id ℝ ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun h 1
  simp at h1

/-! The bounded-multiples lemma, on an interval. -/

example {x : ℝ} (hx : ∀ n : ℕ, n • x ∈ Set.Icc (-1 : ℝ) 1) : x = 0 :=
  Real.eq_zero_of_forall_nsmul_mem_of_isBounded (Metric.isBounded_Icc (-1 : ℝ) 1) hx
