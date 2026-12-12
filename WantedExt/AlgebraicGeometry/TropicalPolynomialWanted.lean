/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.TropicalVariety
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Tropical polynomials and regular Newton subdivisions

A nonzero Laurent polynomial over a valued field tropicalizes to a concave
piecewise-linear function, and its Newton polytope carries the regular subdivision
induced by the coefficient valuations.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.TropicalVarietyWanted

variable {K : Type*} [Field K] {n : ℕ}

/-- **Newton polytope of a Laurent polynomial.** `Newt(f) = conv(supp f) ⊂ ℝⁿ`, the convex hull
of the exponent vectors viewed as real points. This is the Laurent analogue of
`NewtonPolygon.newtonPolygon`, which takes a bivariate polynomial with exponents in `ℕ²`. -/
def newtonPolytope (f : LaurentPoly K n) : Set (Fin n → ℝ) :=
  convexHull ℝ ((fun u : Fin n → ℤ ↦ fun i ↦ (u i : ℝ)) '' (f.coeff.support : Set (Fin n → ℤ)))

/-- **Lifted support.** `{(u, v(c_u)) : u ∈ supp f} ⊂ ℝⁿ × ℝ`, the exponent vectors paired with
the valuations of their coefficients, with `untopD 0` reading the finite value. -/
def liftedSupport (v : AddValuation K (WithTop ℝ)) (f : LaurentPoly K n) :
    Set ((Fin n → ℝ) × ℝ) :=
  {p | ∃ u ∈ f.coeff.support, (∀ i, p.1 i = (u i : ℝ)) ∧ p.2 = (v (f.coeff u)).untopD 0}

/-- **Lifted polyhedron.** `conv{(u, v(c_u))} + {0} × ℝ≥0 ⊂ ℝⁿ⁺¹`, the convex hull of
`liftedSupport v f` swept upward in the last coordinate. -/
def liftedPolyhedron (v : AddValuation K (WithTop ℝ)) (f : LaurentPoly K n) :
    Set ((Fin n → ℝ) × ℝ) :=
  {p | ∃ s ∈ convexHull ℝ (liftedSupport v f), ∃ t : ℝ, 0 ≤ t ∧ p = ⟨s.1, s.2 + t⟩}

/-- **Lower faces.** `F` is a lower face of `P ⊂ ℝⁿ × ℝ` when some linear functional `φ` exposes
`F = {p ∈ P | φ p = c}` as its minimizers over `P`, with positive vertical component
`0 < φ ⟨0, 1⟩`, and the constant `c` is attained on `P`. The attainment conjunct excludes the
empty set, which would otherwise satisfy the definition with `c` below the minimum. -/
def IsLowerFace (P F : Set ((Fin n → ℝ) × ℝ)) : Prop :=
  ∃ φ : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ℝ, ∃ c : ℝ,
    F = {p ∈ P | φ p = c} ∧ (∀ p ∈ P, c ≤ φ p) ∧ 0 < φ ⟨0, 1⟩ ∧ (∃ p ∈ P, φ p = c)

/-- **Regular Newton subdivision.** `Δ_v(f)`, the collection of projections to `ℝⁿ` of the lower
faces of `liftedPolyhedron v f`. Each cell is `Prod.fst '' F` for a lower face `F`. -/
def regularNewtonSubdivision (v : AddValuation K (WithTop ℝ)) (f : LaurentPoly K n) :
    Set (Set (Fin n → ℝ)) :=
  {C | ∃ F, IsLowerFace (liftedPolyhedron v f) F ∧ C = Prod.fst '' F}

/-- **Piecewise-linear functions on `ℝⁿ`.** `g` is piecewise-linear when it agrees pointwise with
one of finitely many affine functions `w ↦ φ w + c`. -/
def IsPiecewiseLinear (g : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ S : Finset (((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ), ∀ w, ∃ φ ∈ S, g w = φ.1 w + φ.2

/-- **Tropical polynomial and regular Newton subdivision** (Maclagan–Sturmfels,
*Introduction to Tropical Geometry*, AMS Graduate Studies in Mathematics 161 (2015),
Section 1.1, Section 2.3 (Definition 2.3.8) and Section 3.1 (Definition 3.1.1), pp. 1–6,
63–65, 94–96; https://doi.org/10.1090/gsm/161). Over the min-plus tropical semiring
`(𝕋, ⊕, ⊙) = (ℝ ∪ {∞}, min, +)`, a nonzero Laurent polynomial `f = ∑_u c_u x^u` over a field
with a real-valued valuation `v : K → ℝ ∪ {∞}` tropicalizes to
`trop(f)(w) = min_u (v(c_u) + u · w)`. The function `g` is characterized pointwise: for every
`w`, `g w` is at most `(tropTerm v f w u).untopD 0` for every `u` in the support and equals it
for some `u` in the support. On the support `c_u ≠ 0`, so `v(c_u)` is finite and `untopD 0`
reads the true value. `g` is concave (`ConcaveOn`) and piecewise-linear (`IsPiecewiseLinear`);
its bend (non-differentiability) locus is `tropicalHypersurface v f`. `newtonPolytope f` is
`conv(supp f)`, the Laurent analogue of `NewtonPolygon.newtonPolygon`, and
`regularNewtonSubdivision v f` collects the projections to `ℝⁿ` of the lower faces of
`liftedPolyhedron v f = conv{(u, v(c_u))} + {0} × ℝ≥0`; its cells cover `newtonPolytope f`,
each cell is the convex hull of finitely many exponent points, and any two cells meet in a
common exposed face (`IsExposed`). -/
def_wanted tropicalPolynomial (v : AddValuation K (WithTop ℝ)) (f : LaurentPoly K n)
    (_hf : f ≠ 0) :
    {g : (Fin n → ℝ) → ℝ //
      (∀ w,
        (∀ u ∈ f.coeff.support, g w ≤ (tropTerm v f w u).untopD 0) ∧
        ∃ u ∈ f.coeff.support, g w = (tropTerm v f w u).untopD 0) ∧
      ConcaveOn ℝ Set.univ g ∧
      IsPiecewiseLinear g ∧
      {w | ¬ DifferentiableAt ℝ g w} = tropicalHypersurface v f ∧
      Set.sUnion (regularNewtonSubdivision v f) = newtonPolytope f ∧
      (∀ C ∈ regularNewtonSubdivision v f, ∃ T : Finset (Fin n → ℝ),
        (T : Set _) ⊆ (fun u : Fin n → ℤ ↦ fun i ↦ (u i : ℝ)) '' (f.coeff.support : Set (Fin n →
          ℤ)) ∧
        C = convexHull ℝ (T : Set _)) ∧
      ∀ C₁ ∈ regularNewtonSubdivision v f, ∀ C₂ ∈ regularNewtonSubdivision v f,
        IsExposed ℝ C₁ (C₁ ∩ C₂) ∧ IsExposed ℝ C₂ (C₁ ∩ C₂)}

end MathlibExt.AlgebraicGeometry.TropicalVarietyWanted
