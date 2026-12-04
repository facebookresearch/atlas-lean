/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.KrullDimensionOne
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! Tests for `MathlibExt.Topology.KrullDimensionOne`. -/

open Set TopologicalSpace

namespace KrullDimensionOneTest

#check @finite_of_isClosed_of_ne_univ_of_topologicalKrullDim_le_one
#check @isClosed_singleton_or_isGenericPoint_of_topologicalKrullDim_le_one
#check @isClosed_singleton_or_eq_genericPoint_of_topologicalKrullDim_le_one

/-- The prime spectrum of a discrete valuation ring has dimension one, so its proper closed
subsets are finite. -/
example {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {F : Set (PrimeSpectrum R)} (hF : IsClosed F) (hne : F ≠ univ) : F.Finite := by
  refine finite_of_isClosed_of_ne_univ_of_topologicalKrullDim_le_one ?_ hF hne
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact (IsDiscreteValuationRing.ringKrullDim_eq_one R).le

/-- In the prime spectrum of a discrete valuation ring, every point is closed or generic. -/
example {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (x : PrimeSpectrum R) :
    IsClosed ({x} : Set (PrimeSpectrum R)) ∨ x = genericPoint (PrimeSpectrum R) := by
  refine isClosed_singleton_or_eq_genericPoint_of_topologicalKrullDim_le_one ?_ x
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact (IsDiscreteValuationRing.ringKrullDim_eq_one R).le

/-- The general statements, in a noetherian quasi-sober irreducible T0 space: a point other than
the generic point is closed, and a proper closed subset is finite. -/
example {T : Type} [TopologicalSpace T] [NoetherianSpace T] [QuasiSober T] [T0Space T]
    [IrreducibleSpace T] (h : topologicalKrullDim T = 1) (x : T) (hx : x ≠ genericPoint T)
    {F : Set T} (hF : IsClosed F) (hne : F ≠ univ) : IsClosed ({x} : Set T) ∧ F.Finite :=
  ⟨(isClosed_singleton_or_eq_genericPoint_of_topologicalKrullDim_le_one h.le x).resolve_right hx,
    finite_of_isClosed_of_ne_univ_of_topologicalKrullDim_le_one h.le hF hne⟩

/-- Without quasi-soberness: in an irreducible T0 space of dimension at most one, a point whose
closure is not the whole space is closed. -/
example {T : Type} [TopologicalSpace T] [T0Space T] [IrreducibleSpace T]
    (h : topologicalKrullDim T ≤ 1) (x : T) (hx : ¬ IsGenericPoint x univ) :
    IsClosed ({x} : Set T) :=
  (isClosed_singleton_or_isGenericPoint_of_topologicalKrullDim_le_one h x).resolve_right hx

end KrullDimensionOneTest
