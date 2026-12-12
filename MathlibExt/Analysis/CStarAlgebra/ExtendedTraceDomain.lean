/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/TraceIdealTransportSupport.lean`
(OpenAI, `openai/math` at `3344da59991ed94f9ba711217b29c1d760badfa6`):
Copyright (c): no holder is named in the upstream source or license files.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (no individual authors are named in the source).
Adapted portion: the construction of `ExtendedTrace.add`.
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

/-- **Extended trace.** Let `A` be a possibly nonunital C*-algebra with its canonical spectral
order. An extended trace is an extended positive weight $\varphi : A_+ \to [0, \infty]$ that is
tracial, $\varphi(x^* x) = \varphi(x x^*)$ for every $x \in A$, and lower semicontinuous on $A_+$
for the norm topology. Neither finiteness nor norm density of its finite square domain is
assumed. -/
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

/-- For extended traces $\varphi, \psi$ and $x \in A$, $(\varphi + \psi)(x^* x) < \infty$ exactly
when $\varphi(x^* x) < \infty$ and $\psi(x^* x) < \infty$: the finite square domain of the sum is
the intersection of the two finite square domains. -/
theorem finiteSquareDomain_add (φ ψ : ExtendedTrace A) :
    (add φ ψ).1.finiteSquareDomain = φ.1.finiteSquareDomain ∩ ψ.1.finiteSquareDomain := by
  ext x
  exact ENNReal.add_lt_top

/-- The norm closure of the finite square domain, as a set and without a density assumption. -/
def closedSquareDomain (φ : ExtendedTrace A) : Set A := closure φ.1.finiteSquareDomain

/-- The closed square domain of a sum is contained in both closed square domains. -/
theorem closedSquareDomain_add_subset (φ ψ : ExtendedTrace A) :
    (add φ ψ).closedSquareDomain ⊆ φ.closedSquareDomain ∩ ψ.closedSquareDomain := by
  unfold closedSquareDomain
  rw [finiteSquareDomain_add]
  exact Set.subset_inter (closure_mono Set.inter_subset_left) (closure_mono Set.inter_subset_right)

end ExtendedTrace
end CStarAlgebra.ScalarWeight
