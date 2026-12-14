/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Minimal spherical area of univalent images of the disc (Hayman–Lingham Problem 6.78)

W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Problem 6.78 (Y. Avci): for `f
∈ S`, what is the minimal spherical area of the stereographic image of `f(𝔻)`, and what is the
extremal function?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import MathlibExt.Analysis.UnivalentClassSSharedDefs

@[expose] public section

namespace MathlibExt.Analysis.MinimalSphericalAreaUnivalentAMR22Problem6078Wanted

/-!
Source: W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200, Problem 6.78 (Y. Avci). UnsolvedMath record UM-02306078
(`AMR-022-6078`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Spherical area is on the unit sphere (total area `4π`): `∫_E 4 / (1 + |w|²)²`, so the unit disc has
area `2π`, half the sphere. The answer is stated as: every `f ∈ S` has area at least `2π`, with
equality exactly when `f(z) = z` for every `z ∈ 𝔻`.
-/

/-- The spherical area of `E ⊆ ℂ` on the unit sphere (total area `4π`) under stereographic
projection: the integral of `4 / (1 + |w| ^ 2) ^ 2` over `E`. -/
noncomputable def sphericalArea (E : Set ℂ) : ℝ :=
  ∫ w in E, 4 / (1 + ‖w‖ ^ 2) ^ 2

/-- Compatibility forward for the class `S` predicate, now shared as
`UnivalentClassSShared.IsNormalizedUnivalent`. For new code, use that directly. -/
@[deprecated "Use `MathlibExt.Analysis.UnivalentClassSShared.IsNormalizedUnivalent` instead."
  (since := "2026-10-23")]
abbrev IsNormalizedUnivalent (f : ℂ → ℂ) : Prop :=
  UnivalentClassSShared.IsNormalizedUnivalent f

/--
**Minimal spherical area of the image of a univalent function.**
Hayman–Lingham Problem 6.78 (Y. Avci) asks for the minimum, over the class $S$ of normalized
univalent functions on the unit disc $\mathbb{D}$, of the spherical area of $f(\mathbb{D})$ and for
the extremal function. The proposition here is the candidate answer that this minimum is $2\pi$
(half the sphere, of total area $4\pi$), attained only by $f(z) = z$: for every $f \in S$ the
spherical area of $f(\mathbb{D})$ is at least $2\pi$, with equality exactly when $f(z) = z$ for
every $z \in \mathbb{D}$.

Source claims: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth
Anniversary Edition (2019), arXiv:1809.07200v2, p. 145. Problem 6.78: "Suppose that $f$ in $S$.
Consider the region $\mathbb{D}(f)$ on the Riemann sphere which is the stereographic projection of
the image of the unit disc under $f$. We can associate with each $f$ in $S$ the spherical area of
$\mathbb{D}(f)$. What is $\min_{f \in S}\{\text{area of } \mathbb{D}(f)\}$, and what is the extremal
function? (Y. Avci)" Update 6.78: "No progress on this problem has been reported to us."

Source: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200v2, Problem 6.78 and Update 6.78, p. 145.
-/
def minimalSphericalAreaOfUnivalentImage : Prop :=
  ∀ f : ℂ → ℂ, UnivalentClassSShared.IsNormalizedUnivalent f →
    2 * Real.pi ≤ sphericalArea (f '' Metric.ball 0 1) ∧
      (sphericalArea (f '' Metric.ball 0 1) = 2 * Real.pi ↔ Set.EqOn f id (Metric.ball 0 1))

/--
**Hayman–Lingham 6.78: the answer $2\pi$, attained only by the identity, as a statement.**
This is the statement that for every $f$ in the class $S$ of normalized univalent functions on the
unit disc $\mathbb{D}$, the image $f(\mathbb{D})$ has spherical area at least $2\pi$, half the area
$4\pi$ of the unit sphere under stereographic projection, with equality exactly when $f(z) = z$ for
every $z \in \mathbb{D}$.

Source claims: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth
Anniversary Edition (2019), arXiv:1809.07200v2, p. 145. Problem 6.78: "Suppose that $f$ in $S$.
Consider the region $\mathbb{D}(f)$ on the Riemann sphere which is the stereographic projection of
the image of the unit disc under $f$. We can associate with each $f$ in $S$ the spherical area of
$\mathbb{D}(f)$. What is $\min_{f \in S}\{\text{area of } \mathbb{D}(f)\}$, and what is the extremal
function? (Y. Avci)" Update 6.78: "No progress on this problem has been reported to us."

Source: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200v2, Problem 6.78 and Update 6.78, p. 145.
-/
public theorem_wanted minimalSphericalAreaOfUnivalentImage_holds :
    minimalSphericalAreaOfUnivalentImage

end MathlibExt.Analysis.MinimalSphericalAreaUnivalentAMR22Problem6078Wanted
