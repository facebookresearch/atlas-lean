/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.LowDegreeDelta

/-!
# The connecting map of continuous cohomology on cocycles

The cocycle recipe applies as stated in every degree and in degrees `0` and `1`, and the degree-`0`
formula applies to the satisfiable `k ⟶ k ⟶ 0` over a compact group.
-/

namespace MathlibExtTest.ContLowDegreeDelta

open CategoryTheory Topology TopRep ContinuousCohomology

variable {k G : Type} [Ring k] [TopologicalSpace k] [IsTopologicalRing k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

section General

variable [LocallyCompactSpace G] {S : ShortComplex (TopRep k G)} (hS : ContShortExact S)

-- The recipe in degree `i → i + 1`.
example {i : ℕ} (z : cocycles S.X₃ i) (y : (homogeneousCochains S.X₂).X i)
    (hy : (cochainsMap (.id G) S.g).f i y = (homogeneousCochains S.X₃).iCycles i z)
    (x : cocycles S.X₁ (i + 1))
    (hx : (cochainsMap (.id G) S.f).f (i + 1) ((homogeneousCochains S.X₁).iCycles (i + 1) x) =
      (homogeneousCochains S.X₂).d i (i + 1) y) :
    δ hS i (i + 1) rfl (π S.X₃ i z) = π S.X₁ (i + 1) x :=
  δ_apply hS rfl z y hy x hx

-- Degree `0`: `(a, b) ↦ b • y - a • y`.
example (z : S.X₃.ρ.invariants) (y : S.X₂) (hy : S.g y = z) (x : cocycles S.X₁ 1)
    (hx : ∀ a b : G, S.f (((homogeneousCochains S.X₁).iCycles 1 x).1 a b) =
      S.X₂.ρ b y - S.X₂.ρ a y) :
    δ hS 0 1 rfl ((zeroIso S.X₃).inv z) = π S.X₁ 1 x :=
  δ₀_apply hS z y hy x hx

-- Degree `1`: `(a, b, e) ↦ y b e - y a e + y a b`.
example (c : cocycles S.X₃ 1) (y : (homogeneousCochains S.X₂).X 1)
    (hy : ∀ a b : G, S.g (y.1 a b) = ((homogeneousCochains S.X₃).iCycles 1 c).1 a b)
    (x : cocycles S.X₁ 2)
    (hx : ∀ a b e : G, S.f (((homogeneousCochains S.X₁).iCycles 2 x).1 a b e) =
      y.1 b e - y.1 a e + y.1 a b) :
    δ hS 1 2 rfl (π S.X₃ 1 c) = π S.X₁ 2 x :=
  δ₁_apply hS c y hy x hx

end General

/-- The trivial representation of `G` on `k`. -/
abbrev trivialRep : TopRep k G := TopRep.of (ContRepresentation.trivial k G k)

/-- The zero representation. -/
abbrev zeroRep : TopRep k G := TopRep.of (ContRepresentation.trivial k G PUnit)

/-- The short complex `k ⟶ k ⟶ 0` given by the identity and the zero map. -/
abbrev idZero : ShortComplex (TopRep k G) :=
  ShortComplex.mk (𝟙 (trivialRep : TopRep k G)) (0 : trivialRep ⟶ (zeroRep : TopRep k G))
    (by simp)

omit [IsTopologicalGroup G] in
theorem idZero_contShortExact : ContShortExact (idZero : ShortComplex (TopRep k G)) where
  isEmbedding_f := IsEmbedding.id
  exact y _ := ⟨y, rfl⟩
  exists_section := ⟨ContinuousMap.const _ 0, fun _ ↦ rfl⟩
  continuous_smul := continuous_snd

-- The degree-`0` formula for `k ⟶ k ⟶ 0` over a compact group, with the lift `0` of `0`.
example [CompactSpace G] :
    δ idZero_contShortExact 0 1 rfl ((zeroIso (zeroRep : TopRep k G)).inv 0) =
      π (trivialRep : TopRep k G) 1 0 :=
  δ₀_apply idZero_contShortExact 0 0 rfl 0 (fun _ _ ↦ by simp)

end MathlibExtTest.ContLowDegreeDelta
