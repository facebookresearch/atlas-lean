/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves

/-!
# Local coordinate representatives of smooth bundle sections

On the intersection of a section's open domain and a bundle frame, one can compute smoothness and
connection values using any function that agrees with the section in that frame. In particular,
the extension by zero outside the section's domain does not affect the derivative at points of the
intersection.
-/

open TopologicalSpace Set
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open scoped Manifold ContDiff Matrix

namespace MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  {r : ℕ} (B : SmoothComplexBundle n M r)

private theorem coordinateSection_eqOn_of_localTriv (i : Fin B.count) (U : Opens M)
    (s : RoughSection B U) (f : M → FiberCoordinates r)
    (hf : ∀ (x : U), x.val ∈ B.core.baseSet i →
      f x.val = ((B.core.localTriv i) ⟨x.val, s x⟩).2) :
    EqOn (coordinateSection B i U s) f ((U : Set M) ∩ B.core.baseSet i) := by
  classical
  intro x hx
  have hxU : x ∈ U := hx.1
  rw [coordinateSection, dite_eq_left hxU]
  exact (hf ⟨x, hxU⟩ hx.2).symm

/-- **Smoothness in local representatives.** A section on an open set of a smooth complex bundle
is smooth if and only if any family of functions representing it on the respective frame overlaps
is real-smooth there. -/
public theorem isSmoothSection_iff_of_localTriv (U : Opens M) (s : RoughSection B U)
    (f : Fin B.count → M → FiberCoordinates r)
    (hf : ∀ i (x : U), x.val ∈ B.core.baseSet i →
      f i x.val = ((B.core.localTriv i) ⟨x.val, s x⟩).2) :
    IsSmoothSection B U s ↔ ∀ i, ContMDiffOn 𝓘(ℝ, Coordinates n) 𝓘(ℝ, FiberCoordinates r) ∞
      (f i) ((U : Set M) ∩ B.core.baseSet i) := by
  unfold IsSmoothSection
  exact forall_congr' fun i ↦ contMDiffOn_congr
    (coordinateSection_eqOn_of_localTriv B i U s (f i) (hf i))

/-- **Connection value in a local representative.** At a point in an open section domain and
bundle frame, the connection value in a tangent direction is the real manifold derivative of any
function representing the section on that overlap, plus the given matrix applied to that function
at the point. -/
public theorem connectionValue_eq_of_localTriv (A : OneFormValue B) (i : Fin B.count)
    (U : Opens M) (s : RoughSection B U) (f : M → FiberCoordinates r)
    (hf : ∀ (y : U), y.val ∈ B.core.baseSet i →
      f y.val = ((B.core.localTriv i) ⟨y.val, s y⟩).2)
    (x : U) (hx : x.val ∈ B.core.baseSet i) (u : Coordinates n) :
    connectionValue B A i U s x u =
      (show FiberCoordinates r from
        mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, FiberCoordinates r) f x.val u) +
        A i x.val u *ᵥ f x.val := by
  have hmem : x.val ∈ (U : Set M) ∩ B.core.baseSet i := ⟨x.property, hx⟩
  have hopen := U.isOpen.inter (B.core.isOpen_baseSet i)
  have heq := coordinateSection_eqOn_of_localTriv B i U s f hf
  have hderiv : coordinateSection B i U s =ᶠ[nhds x.val] f :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) heq
  unfold connectionValue
  rw [mfderivWithin_of_isOpen hopen hmem, hderiv.mfderiv_eq, heq hmem]
  rfl

/-- **Restriction of local representatives.** A function representing a section in a frame on an
open set still represents its restriction in that frame on any smaller open set. -/
public theorem localTriv_restrictSection (i : Fin B.count) {U V : Opens M} (h : V ≤ U)
    (s : RoughSection B U) (f : M → FiberCoordinates r)
    (hf : ∀ (x : U), x.val ∈ B.core.baseSet i →
      f x.val = ((B.core.localTriv i) ⟨x.val, s x⟩).2)
    (x : V) (hx : x.val ∈ B.core.baseSet i) :
    f x.val = ((B.core.localTriv i) ⟨x.val, restrictSection B h s x⟩).2 :=
  hf ⟨x.val, h x.property⟩ hx

end MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves
