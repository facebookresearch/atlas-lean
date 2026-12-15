/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import MathlibExt.Probability.Geometry.IsotropicConstant
public import WantedExt.Probability.IsotropicConvexBodyVarianceConjectureWanted

/-!
# Isotropic position of a convex body: existence, uniqueness and the isotropic constant

A convex body `K ⊂ ℝⁿ` is in isotropic position (`IsIsotropicConvexBody`) if it has volume `1`,
barycentre `0` and `∫_K xᵢ xⱼ = L² δᵢⱼ` for some `L`. This module states that every convex body
has an affine image in isotropic position, that this image is unique up to orthogonal maps, and,
for the isotropic constant `L_K` (`bodyIsotropicConstant`), that `L_K` is invariant under
invertible affine maps and equals `|L|` in isotropic position.

Source: A. Giannopoulos, *Notes on isotropic convex bodies*, lecture notes, Warsaw, October 2003,
http://math.ntua.gr/~apgiannop/isotropic-bodies.pdf, Sections 1.1–1.3. It follows V. D. Milman
and A. Pajor, *Isotropic position and inertia ellipsoids and zonoids of the unit ball of a normed
`n`-dimensional space*, in *Geometric Aspects of Functional Analysis*, Lecture Notes in
Mathematics 1376, Springer (1989), 64–104, doi:10.1007/bfb0090049, and the material is in
S. Brazitikos, A. Giannopoulos, P. Valettas and B.-H. Vritsiou, *Geometry of Isotropic Convex
Bodies*, AMS Mathematical Surveys and Monographs 196 (2014), Chapter 2, doi:10.1090/surv/196.
-/

@[expose] public section

namespace MathlibExt.Geometry.IsotropicPositionWanted

open MeasureTheory
open MathlibExt.Probability.IsotropicConvexBodyVarianceConjectureWanted
open MathlibExt.Probability.IsotropicConstant

/-- **Every convex body has an affine image in isotropic position.** For every convex body
`K ⊂ ℝⁿ` (compact, convex, with nonempty interior) there is an invertible affine map `T` of `ℝⁿ`
such that `T(K)` is in isotropic position: it has volume `1`, barycentre `0` and
`∫_{T(K)} xᵢ xⱼ = L² δᵢⱼ` for some `L`.

Source: A. Giannopoulos, *Notes on isotropic convex bodies*, Warsaw, 2003,
http://math.ntua.gr/~apgiannop/isotropic-bodies.pdf, Proposition 1.1.1, for a body with
barycentre at the origin and a linear `T`. The source does not prove the statement for a body
with another barycentre; a translation reduces it to that case. -/
theorem_wanted exists_affineEquiv_isIsotropicConvexBody {n : ℕ} (K : Set (Rn n))
    (hK : IsConvexBody K) :
    ∃ T : Rn n ≃ᵃ[ℝ] Rn n, IsIsotropicConvexBody (T '' K)

/-- **The isotropic position is unique up to orthogonal maps.** Let `K ⊂ ℝⁿ` be a convex body in
isotropic position and let `T` be an invertible affine map of `ℝⁿ`. Then `T(K)` is in isotropic
position if and only if `T` is an orthogonal map: a linear isometry of `ℝⁿ`. So any two isotropic
affine images of a convex body differ by an orthogonal map, and every orthogonal image of an
isotropic body is isotropic.

Source: A. Giannopoulos, *Notes on isotropic convex bodies*, Warsaw, 2003,
http://math.ntua.gr/~apgiannop/isotropic-bodies.pdf, Theorem 1.1.2 (two isotropic positions
`T(K)`, `T ∈ SL(n)`, of a body of volume `1` and barycentre `0` differ by some `U ∈ O(n)`) and
Remark 1(ii) (an orthogonal image of an isotropic body is isotropic). The source does not prove
the form for an affine `T`; that `T` fixes the origin and has determinant `±1` follows from the
barycentre and volume conditions. -/
theorem_wanted isIsotropicConvexBody_image_iff {n : ℕ} {K : Set (Rn n)}
    (hK : IsIsotropicConvexBody K) (T : Rn n ≃ᵃ[ℝ] Rn n) :
    IsIsotropicConvexBody (T '' K) ↔ ∃ U : Rn n ≃ₗᵢ[ℝ] Rn n, ∀ x, T x = U x

/-- **The isotropic constant is affine invariant.** Let `K` and `K'` be full-dimensional convex
bodies in `ℝⁿ` and let `T` be an invertible affine map of `ℝⁿ` with `K' = T(K)`. Then
`L_{K'} = L_K`, where `L_K = (det Cov(K) / vol(K)²)^{1/(2n)}` is the isotropic constant
(`bodyIsotropicConstant`). The supremum `L_n` of `L_K` over the bodies of dimension `n`
(`dimensionBodySupremum`) depends on `n` alone.

Source: A. Giannopoulos, *Notes on isotropic convex bodies*, Warsaw, 2003,
http://math.ntua.gr/~apgiannop/isotropic-bodies.pdf, (1.2.1) (`L_K` depends only on the linear
class of a body with barycentre at the origin) and Section 1.3, Remark 2, (1.3.17)–(1.3.18)
(`det M(K) = L_K^{2n}` for a body of volume `1` and barycentre `0`, invariant under `SL(n)`). The
source does not prove the statement for the determinant formula and affine maps; it follows from
`Cov(T(K)) = A Cov(K) Aᵀ` and `vol(T(K)) = |det A| vol(K)` for `T x = A x + b`. -/
theorem_wanted bodyIsotropicConstant_eq_of_affineEquiv {n : ℕ} (K K' : FullDimensionalBody n)
    (T : Rn n ≃ᵃ[ℝ] Rn n) (hT : (K'.body : Set (Rn n)) = T '' K.body) :
    bodyIsotropicConstant K' = bodyIsotropicConstant K

/-- **In isotropic position the constant `L` is the isotropic constant.** Let `K` be a
full-dimensional convex body in `ℝⁿ` in isotropic position, with `∫_K xᵢ xⱼ = L² δᵢⱼ`. Then
`L_K = |L|`, so `∫_K ⟨x, θ⟩² = L_K²` for every unit vector `θ`.

Source: A. Giannopoulos, *Notes on isotropic convex bodies*, Warsaw, 2003,
http://math.ntua.gr/~apgiannop/isotropic-bodies.pdf, (1.2.2) and Section 1.3, Remark 2, (1.3.18).
-/
theorem_wanted bodyIsotropicConstant_eq_abs_of_isIsotropicConvexBody {n : ℕ}
    (K : FullDimensionalBody n) (L : ℝ) (hK : IsIsotropicConvexBody (K.body : Set (Rn n)))
    (hL : ∀ i j, ∫ x in (K.body : Set (Rn n)), x i * x j = if i = j then L ^ 2 else 0) :
    bodyIsotropicConstant K = |L|

end MathlibExt.Geometry.IsotropicPositionWanted
