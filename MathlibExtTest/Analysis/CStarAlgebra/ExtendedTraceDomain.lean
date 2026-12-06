/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.CStarAlgebra.ExtendedTraceDomain

open CStarAlgebra.ScalarWeight
open scoped ENNReal

-- The zero trace is finite everywhere, so adding it imposes no domain restriction.
example {A : Type*} [NonUnitalCStarAlgebra A] (φ : ExtendedTrace A) :
    (ExtendedTrace.add φ ⟨zeroWeight A, zeroWeight_isTracial,
      zeroWeight_isNormLowerSemicontinuous⟩).1.finiteSquareDomain = φ.1.finiteSquareDomain := by
  rw [ExtendedTrace.finiteSquareDomain_add]
  simp only [zeroWeight_finiteSquareDomain, Set.inter_univ]

-- If one summand takes the value infinity on x*x, the sum excludes x, regardless of the
-- other summand. No hypothesis about the density of either domain enters the argument.
example {A : Type*} [NonUnitalCStarAlgebra A] (φ ψ : ExtendedTrace A) (x : A)
    (hinf : ψ.1.value (leftSquare x) = ⊤) : x ∉ (ExtendedTrace.add φ ψ).1.finiteSquareDomain := by
  rw [ExtendedTrace.finiteSquareDomain_add]
  intro hx
  have hfin : ψ.1.value (leftSquare x) < ⊤ := hx.2
  simp [hinf] at hfin

-- A norm limit of elements in the sum's finite domain belongs to each summand's closed
-- domain, even without any assumption that the limit itself has finite square trace.
example {A : Type*} [NonUnitalCStarAlgebra A] (φ ψ : ExtendedTrace A) (u : ℕ → A) (x : A)
    (hu : ∀ n, u n ∈ (ExtendedTrace.add φ ψ).1.finiteSquareDomain)
    (hx : Filter.Tendsto u Filter.atTop (nhds x)) :
    x ∈ closure φ.1.finiteSquareDomain ∧ x ∈ closure ψ.1.finiteSquareDomain := by
  apply ExtendedTrace.closedSquareDomain_add_subset φ ψ
  exact isClosed_closure.mem_of_tendsto hx (.of_forall fun n ↦ subset_closure (hu n))
