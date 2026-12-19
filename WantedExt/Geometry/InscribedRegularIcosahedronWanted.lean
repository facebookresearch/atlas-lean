/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

@[expose] public section

namespace MathlibExt.Geometry.InscribedRegularIcosahedronWanted

/-- **Inscribing a regular icosahedron in a sphere.** Let `c` be a center in Euclidean
three-space and let `D > 0` be a diameter. For any circle center `o` in Euclidean two-space
and radius `r > 0` with `5 * r ^ 2 = D ^ 2`, there exist a regular convex pentagon `Q`
with all five vertices on the circle of center `o` and radius `r`, and a regular convex
icosahedron `P` with all twelve vertices on the sphere of center `c` and radius `D / 2`.
Every edge of `P` has the same length as every side of `Q`.

The polytopes are represented by finite nonempty vertex sets equal to the extreme points
of their convex hulls. Regularity means full dimension and transitivity of affine-isometric
symmetries on flags. A flag in dimension `n` is a sequence of nonempty exposed faces
`F₀ ⊊ ⋯ ⊊ Fₙ₋₁` with the affine dimension of `Fₖ` equal to `k`. An edge or side is a
segment joining distinct vertices that is an exposed face of the convex hull.
Construction is expressed as geometric existence.

Source: Euclid, *Elements*, Book XIII, Proposition 16, construction and corollary
(https://mathcs.clarku.edu/~djoyce/elements/bookXIII/propXIII16.html). -/
public theorem_wanted inscribed_regular_icosahedron
    (c : EuclideanSpace ℝ (Fin 3)) (o : EuclideanSpace ℝ (Fin 2)) (D r : ℝ)
    (hD : 0 < D) (hr : 0 < r) (hRadius : 5 * r ^ 2 = D ^ 2) :
    let isFlag (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
        (F : Fin n → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
      (∀ k, IsExposed ℝ K (F k) ∧ (F k).Nonempty) ∧
      (∀ k : Fin n, Module.finrank ℝ (vectorSpan ℝ (F k)) = k.val) ∧
      ∀ i j : Fin n, i < j → F i ⊂ F j
    let regular (n : ℕ) (V : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
      let K := convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))
      V.Nonempty ∧
      (V : Set (EuclideanSpace ℝ (Fin n))) = Set.extremePoints ℝ K ∧
      Module.finrank ℝ (vectorSpan ℝ K) = n ∧
      ∀ F G : Fin n → Set (EuclideanSpace ℝ (Fin n)),
        isFlag n K F → isFlag n K G →
        ∃ φ : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n),
          (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) '' K = K ∧
          ∀ k : Fin n,
            (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) '' F k = G k
    ∃ (Q : Finset (EuclideanSpace ℝ (Fin 2)))
      (P : Finset (EuclideanSpace ℝ (Fin 3))),
      regular 2 Q ∧
      Q.card = 5 ∧
      (∀ x ∈ Q, x ∈ Metric.sphere o r) ∧
      regular 3 P ∧
      P.card = 12 ∧
      (∀ x ∈ P, x ∈ Metric.sphere c (D / 2)) ∧
      ∀ (x y : EuclideanSpace ℝ (Fin 3)) (u v : EuclideanSpace ℝ (Fin 2)),
        x ∈ P → y ∈ P → x ≠ y →
        IsExposed ℝ (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3))))
          (segment ℝ x y) →
        u ∈ Q → v ∈ Q → u ≠ v →
        IsExposed ℝ (convexHull ℝ (Q : Set (EuclideanSpace ℝ (Fin 2))))
          (segment ℝ u v) →
        dist x y = dist u v

end MathlibExt.Geometry.InscribedRegularIcosahedronWanted
