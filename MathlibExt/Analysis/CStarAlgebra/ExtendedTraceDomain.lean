/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.CStarAlgebra.Weight
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Extended traces and their square domains

An extended trace is a norm-lower-semicontinuous tracial positive weight. Its square domain
need not be dense. Addition is pointwise; an adjoint square has finite sum precisely when
each summand is finite.

Source: *Trace ideal transport support*, `TraceConeClassification.ExtendedTrace`,
<https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/TraceIdealTransportSupport.lean>.
-/

@[expose] public section

namespace CStarAlgebra.ScalarWeight

open scoped ENNReal

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- A norm-lower-semicontinuous extended trace on the positive cone of a possibly nonunital
C*-algebra. Neither finiteness nor density is required. -/
abbrev ExtendedTrace (A : Type*) [NonUnitalCStarAlgebra A] :=
  {φ : Weight A // φ.IsTracial ∧ φ.IsNormLowerSemicontinuous}

namespace ExtendedTrace

/-- Pointwise addition of extended traces. -/
def add (φ ψ : ExtendedTrace A) : ExtendedTrace A :=
  ⟨{ value := fun a ↦ φ.1.value a + ψ.1.value a
     zero_value := by rw [φ.1.zero_value, ψ.1.zero_value, add_zero]
     add_value := by intro a b; rw [φ.1.add_value, ψ.1.add_value]; ac_rfl
     smul_value := by intro r a; rw [φ.1.smul_value, ψ.1.smul_value, mul_add] },
    fun x ↦ congrArg₂ (· + ·) (φ.2.1 x) (ψ.2.1 x), φ.2.2.add ψ.2.2⟩

/-- The finite square domain of the sum is the intersection, including for traces that can
attain infinity. -/
theorem finiteSquareDomain_add (φ ψ : ExtendedTrace A) :
    (add φ ψ).1.finiteSquareDomain = φ.1.finiteSquareDomain ∩ ψ.1.finiteSquareDomain := by
  ext x
  exact ENNReal.add_lt_top

/-- The norm closure of the finite square domain, as a set and without a density assumption. -/
def closedSquareDomain (φ : ExtendedTrace A) : Set A := closure φ.1.finiteSquareDomain

/-- The closed square domain of a sum is contained in both closed square domains. The proof
uses monotonicity of closure, not an interchange of closure and intersection. -/
theorem closedSquareDomain_add_subset (φ ψ : ExtendedTrace A) :
    (add φ ψ).closedSquareDomain ⊆ φ.closedSquareDomain ∩ ψ.closedSquareDomain := by
  unfold closedSquareDomain
  rw [finiteSquareDomain_add]
  exact Set.subset_inter (closure_mono Set.inter_subset_left) (closure_mono Set.inter_subset_right)

end ExtendedTrace
end CStarAlgebra.ScalarWeight
