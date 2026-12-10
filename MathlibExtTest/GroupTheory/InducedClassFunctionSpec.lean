/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InducedClassFunctionSpec
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the induced class function specification

Over `ℂ`, the induction of a class function on a subgroup, extended by zero, is a class function
on the group and is given by the normalized average over conjugates.
-/

@[expose] public section

namespace MathlibExtTest.GroupTheory.InducedClassFunctionSpec

open MathlibExt.GroupTheory.ClassFunctionWanted MathlibExt.GroupTheory.InducedClassFunctionSpec

open scoped Classical in
example (G : Type) [Group G] [Fintype G] (H : Subgroup G) (ψ : H → ℂ)
    (hψ : IsClassFunction ψ) :
    IsClassFunction (ClassFunction.induced H (fun x => if hx : x ∈ H then ψ ⟨x, hx⟩ else 0)) :=
  (induced_classFunction_spec G H ℂ ψ hψ).2.1

open scoped Classical in
example (G : Type) [Group G] [Fintype G] (H : Subgroup G) (ψ : H → ℂ)
    (hψ : IsClassFunction ψ) (g : G) :
    ClassFunction.induced H (fun x => if hx : x ∈ H then ψ ⟨x, hx⟩ else 0) g =
      (Nat.card H : ℂ)⁻¹ *
        ∑ x : G, if hx : x * g * x⁻¹ ∈ H then ψ ⟨x * g * x⁻¹, hx⟩ else 0 :=
  (induced_classFunction_spec G H ℂ ψ hψ).2.2 g

end MathlibExtTest.GroupTheory.InducedClassFunctionSpec
