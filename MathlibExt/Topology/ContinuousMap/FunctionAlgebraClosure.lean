/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.RCLike.Basic

/-!
# Uniform closure of a function algebra

Let `X` be a compact metric space and `K` be `ℝ` or `ℂ`. If a set `A` of continuous functions
`X → K` is closed under pointwise addition, pointwise multiplication and multiplication by
scalars, so is its closure in `C(X, K)`, whose topology is that of the uniform metric. Addition,
multiplication and each scalar multiplication are continuous on `C(X, K)`, so they map the closure
of `A` into the closure of its image (`map_mem_closure₂`, `map_mem_closure`). The set `A` need not
contain the constant function `1`.

Source: Jiří Lebl, *Basic Analysis II: Introduction to Real Analysis, Volume II*, v6.3, §11.7,
Proposition 11.7.6.
-/

namespace MetaMathlibExt

open Set

@[expose] public section

/-- **Uniform closure of a function algebra.** Let `X` be a compact metric space, `K` be `ℝ` or
`ℂ`, and let `A ⊆ C(X, K)` be closed under pointwise addition, pointwise multiplication and
multiplication by every scalar `c : K`. Then the closure of `A` in `C(X, K)`, for its topology of
uniform convergence, is again closed under these three operations.

Source: Jiří Lebl, *Basic Analysis II: Introduction to Real Analysis, Volume II*, v6.3, §11.7,
Proposition 11.7.6. -/
public theorem closure_add_mul_smul_mem {X K : Type*} [MetricSpace X] [CompactSpace X]
    [RCLike K] (A : Set C(X, K)) (hadd : ∀ f ∈ A, ∀ g ∈ A, f + g ∈ A)
    (hmul : ∀ f ∈ A, ∀ g ∈ A, f * g ∈ A) (hsmul : ∀ c : K, ∀ f ∈ A, c • f ∈ A) :
    (∀ f ∈ closure A, ∀ g ∈ closure A, f + g ∈ closure A) ∧
      (∀ f ∈ closure A, ∀ g ∈ closure A, f * g ∈ closure A) ∧
      ∀ c : K, ∀ f ∈ closure A, c • f ∈ closure A :=
  ⟨fun _ hf _ hg => map_mem_closure₂ continuous_add hf hg hadd,
    fun _ hf _ hg => map_mem_closure₂ continuous_mul hf hg hmul,
    fun c _ hf => map_mem_closure (continuous_const_smul c) hf (fun f hf => hsmul c f hf)⟩

end

end MetaMathlibExt
