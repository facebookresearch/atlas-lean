/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DiscreteValuationRing.TraceOfMaximalIdealPow

/-!
# Elements of trace one with bounded denominator

Let `A` be a discrete valuation ring with fraction field `K`, and let `B` be a Dedekind domain
with fraction field `L ⊇ K`, an `A`-algebra compatibly with `K → L`. If the trace `Tr_{L/K}(B)`
contains `(maximalIdeal A) ^ j`, then there is `x ∈ L` with `Tr_{L/K}(x) = 1` whose denominator is
at most `(maximalIdeal A) ^ j`: `x` lies in the fractional ideal `((maximalIdeal A) B) ^ (-j)` of
`L`. When `B` is a discrete valuation ring, the integral closure of `A` in `L` with `L/K` finite
separable, `differentIdeal A B = maximalIdeal B ^ m` and `e` is the ramification index, the trace
ideal is `(maximalIdeal A) ^ ⌊m / e⌋`, so one may take `j = ⌊m / e⌋`.

The argument is the proof of Corollary 1.96 of J.-M. Fontaine and Y. Ouyang, *Theory of p-adic
Galois Representations* (book draft), §1.4.2, p. 38: take `α ∈ B` whose trace generates
`(maximalIdeal A) ^ j` and put `x = α / Tr_{L/K}(α)`. That corollary is stated over a totally
ramified `ℤ_p`-extension `K_∞` of a `p`-adic field, which is not discretely valued, and for every
bound `a > 0`; it is not covered here.

## Main results

* `IsDiscreteValuationRing.exists_trace_eq_one_mem_zpow_of_le_map_trace`: if
  `(maximalIdeal A) ^ j ≤ Tr_{L/K}(B)`, there is `x` with `Tr_{L/K}(x) = 1` in
  `((maximalIdeal A) B) ^ (-j)`.
* `IsDiscreteValuationRing.exists_trace_eq_one_mem_zpow`: the same with `j = ⌊m / e⌋`.
-/

@[expose] public section

open IsLocalRing
open scoped nonZeroDivisors

namespace IsDiscreteValuationRing

section TraceIdeal

variable (A K L B : Type*) [CommRing A] [CommRing B] [Field K] [Field L]
  [Algebra A B] [Algebra K L] [Algebra A K] [Algebra A L] [Algebra B L]
  [IsScalarTower A B L] [IsScalarTower A K L] [IsDomain A] [IsFractionRing A K]
  [IsFractionRing B L] [IsDiscreteValuationRing A] [IsDedekindDomain B]

/-- **An element of trace one with bounded denominator.** Let $A$ be a discrete valuation ring
with maximal ideal $\mathfrak{m}_A$ and fraction field $K$, let $L$ be a field extension of $K$,
and let $B$ be a Dedekind domain with fraction field $L$ that is an $A$-algebra compatibly with
$K \to L$. Let $j$ be an integer such that the image $\operatorname{Tr}_{L/K}(B)$ contains
$\mathfrak{m}_A^j$. Then there is $x \in L$ with $\operatorname{Tr}_{L/K}(x) = 1$ and
$x \in (\mathfrak{m}_A B)^{-j}$.

This is the argument of Fontaine–Ouyang, Corollary 1.96: with a uniformizer $\pi$ of $A$ and
$\alpha \in B$ such that $\operatorname{Tr}_{L/K}(\alpha) = \pi^j$, take $x = \alpha / \pi^j$. -/
theorem exists_trace_eq_one_mem_zpow_of_le_map_trace (j : ℤ)
    (hj : (((maximalIdeal A : FractionalIdeal A⁰ K) ^ j : FractionalIdeal A⁰ K) :
        Submodule A K) ≤
      Submodule.map ((Algebra.trace K L).restrictScalars A)
        (((1 : FractionalIdeal B⁰ L) : Submodule B L).restrictScalars A)) :
    ∃ x : L, Algebra.trace K L x = 1 ∧
      x ∈ ((Ideal.map (algebraMap A B) (maximalIdeal A) : Ideal B) : FractionalIdeal B⁰ L) ^
        (-j) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hπK : algebraMap A K π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hπ.ne_zero
  -- `π ^ j` lies in the trace of `B`
  have hmem : algebraMap A K π ^ j ∈
      (((maximalIdeal A : FractionalIdeal A⁰ K) ^ j : FractionalIdeal A⁰ K) : Submodule A K) := by
    rw [hπ.maximalIdeal_eq, FractionalIdeal.coeIdeal_span_singleton, ← map_zpow₀,
      FractionalIdeal.coeToSubmodule_spanSingleton]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨α, hα, htr⟩ := Submodule.mem_map.mp (hj hmem)
  obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff B⁰).mp hα
  change Algebra.trace K L (algebraMap B L b) = algebraMap A K π ^ j at htr
  refine ⟨algebraMap K L (algebraMap A K π ^ (-j)) * algebraMap B L b, ?_, ?_⟩
  · rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, htr, ← zpow_add₀ hπK,
      neg_add_cancel, zpow_zero]
  · rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton,
      FractionalIdeal.coeIdeal_span_singleton, ← map_zpow₀, FractionalIdeal.mem_spanSingleton]
    refine ⟨b, ?_⟩
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A K L,
      map_zpow₀ (algebraMap K L), mul_comm]

end TraceIdeal

section Different

variable (A K L B : Type*) [CommRing A] [CommRing B] [Field K] [Field L]
  [Algebra A B] [Algebra K L] [Algebra A K] [Algebra A L] [Algebra B L]
  [IsScalarTower A B L] [IsScalarTower A K L] [IsDomain A] [IsDomain B] [IsFractionRing A K]
  [IsFractionRing B L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [IsIntegralClosure B A L] [IsDiscreteValuationRing A] [IsDiscreteValuationRing B]
  [Module.IsTorsionFree A B]

/-- **An element of trace one with denominator bounded by the different.** Let $A$ and $B$ be
discrete valuation rings with fraction fields $K$ and $L$, where $L/K$ is a finite separable
extension, $B$ is the integral closure of $A$ in $L$, and $B$ is torsion-free as an $A$-module.
Let $e$ be the ramification index of $\mathfrak{m}_B$ over $A$, and suppose that the different
ideal of $B$ over $A$ is $\mathfrak{m}_B^m$. Then there is $x \in L$ with
$\operatorname{Tr}_{L/K}(x) = 1$ and $x \in (\mathfrak{m}_A B)^{-r}$, where
$r = \lfloor m/e \rfloor$.

Fontaine–Ouyang, Corollary 1.79, is stated for a finite extension $L/K$ of $p$-adic fields with
ramification index $e$: if the different is $\mathfrak{m}_L^m$, then
$\operatorname{Tr}(\mathfrak{m}_L^n) = \mathfrak{m}_K^{\lfloor (m+n)/e \rfloor}$ for every integer
$n$. For the discrete valuation rings here, the trace ideal $\operatorname{Tr}_{L/K}(B)$ is
$\mathfrak{m}_A^r$ by `IsDiscreteValuationRing.map_trace_maximalIdeal_zpow` at $n = 0$, and $x$ is
obtained from it as in the proof of their Corollary 1.96. -/
theorem exists_trace_eq_one_mem_zpow (m : ℕ) (hm : differentIdeal A B = maximalIdeal B ^ m) :
    ∃ x : L, Algebra.trace K L x = 1 ∧
      x ∈ ((Ideal.map (algebraMap A B) (maximalIdeal A) : Ideal B) : FractionalIdeal B⁰ L) ^
        (-⌊(m : ℚ) / ((maximalIdeal B).ramificationIdx A : ℚ)⌋) := by
  have h := map_trace_maximalIdeal_zpow A K L B m hm 0
  rw [zpow_zero, add_zero, Int.cast_natCast] at h
  exact exists_trace_eq_one_mem_zpow_of_le_map_trace A K L B _ h.ge

end Different

end IsDiscreteValuationRing
