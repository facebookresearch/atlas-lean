/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Domain.BoundedLipschitzDomain
public import MathlibExt.Analysis.PDE.CylinderSobolev
public import WantedExt.Analysis.ShapeRegularAffineScalingWanted
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Convex.Star

/-!
# The Bramble–Hilbert lemma

On a bounded open domain star-shaped with respect to a ball, the averaged Taylor polynomial of
order `k` over that ball approximates a Sobolev function with the scaling `h^{k-j}` in the
Sobolev seminorm of each order `j ≤ k`, with a constant depending on the domain only through its
chunkiness parameter; consequently a bounded linear functional, or a continuous seminorm, that
annihilates the polynomials of degree at most `k - 1` is bounded by the top-order seminorm.
-/

@[expose] public section

namespace WantedExt.Analysis.BrambleHilbertWanted

open MeasureTheory
open scoped ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev (IsWeakDerivOn MemSobolevOn multiIndices sobolevNorm)
open MathlibExt.Analysis.ShapeRegularAffineScalingWanted (sobolevSeminorm)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)

variable {d : ℕ}

def IsStarShapedWithRespectToBall (D : Set (E d)) (c : E d) (ρ : ℝ) : Prop :=
  0 < ρ ∧ Metric.ball c ρ ⊆ D ∧ ∀ y ∈ Metric.ball c ρ, StarConvex ℝ y D

def IsCutoffFunction (c : E d) (ρ : ℝ) (φ : E d → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ (∀ y, 0 ≤ φ y) ∧ tsupport φ = Metric.closedBall c ρ ∧ ∫ y, φ y = 1

noncomputable def averagedTaylorPolynomial (m : ℕ) (c : E d) (ρ : ℝ) (φ : E d → ℝ)
    (g : (Fin d → ℕ) → E d → ℝ) (x : E d) : ℝ :=
  ∫ y in Metric.ball c ρ, (∑ α ∈ multiIndices d m,
    (∏ i, (x i - y i) ^ α i) / (∏ i, (Nat.factorial (α i) : ℝ)) * g α y) * φ y

def IsPolynomialOfDegreeLE (m : ℕ) (q : E d → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ m ∧ ∀ x, q x = MvPolynomial.eval (fun i => x i) P

def IsLinearOn (S : Set (E d → ℝ)) (f : (E d → ℝ) → ℝ) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, f (u + v) = f u + f v) ∧ ∀ a : ℝ, ∀ u ∈ S, f (a • u) = a * f u

def IsSeminormOn (S : Set (E d → ℝ)) (f : (E d → ℝ) → ℝ) : Prop :=
  (∀ u ∈ S, 0 ≤ f u) ∧ (∀ u ∈ S, ∀ v ∈ S, f (u + v) ≤ f u + f v) ∧
    ∀ a : ℝ, ∀ u ∈ S, f (a • u) = |a| * f u

def IsAnnihilatingBoundedFunctional (k : ℕ) (p : ℝ≥0∞) (D : Set (E d)) (m : ℕ) (M : ℝ≥0)
    (f : (E d → ℝ) → ℝ) : Prop :=
  (IsLinearOn {u | MemSobolevOn k p D u} f ∨ IsSeminormOn {u | MemSobolevOn k p D u} f) ∧
    (∀ q, IsPolynomialOfDegreeLE m q → f q = 0) ∧
    ∀ u, MemSobolevOn k p D u → ENNReal.ofReal |f u| ≤ (M : ℝ≥0∞) * sobolevNorm k p D u

/-- **Bramble–Hilbert lemma.** Let `d ≥ 1`, let `k ≥ 1` be an integer, let `1 ≤ p ≤ ∞` (`p ≤ ∞`
is automatic for `p : ℝ≥0∞`), and let `γ : ℝ`. Write `E d` for `ℝᵈ`, `‖u‖_{W^{k,p}(D)}` for
`sobolevNorm k p D u = ∑_{|α| ≤ k} ‖D^α u‖_{L^p(D)}` (`⊤` when a weak derivative of order at
most `k` is missing), `u ∈ W^{k,p}(D)` for `MemSobolevOn k p D u`, and `|u|_{W^{j,p}(D)}` for the
exact-order seminorm `sobolevSeminorm j p D u = ∑_{|α| = j} ‖D^α u‖_{L^p(D)}` of the
shape-regular scaling module. `P_m` is the set of functions `ℝᵈ → ℝ` given everywhere by a
polynomial of total degree at most `m` (`IsPolynomialOfDegreeLE`, through `MvPolynomial`), so
`P_{k-1}` is the space the page calls `𝒫_{k-1}(D)`. `D ⊆ ℝᵈ` is a bounded open set star-shaped
with respect to the open ball `B = B(c, ρ)` of radius `ρ > 0` contained in `D`
(`IsStarShapedWithRespectToBall`: `ρ > 0`, `B ⊆ D`, and `D` is star-shaped about every point of
`B` (`StarConvex ℝ y D` for `y ∈ B`), so that the segment from any `y ∈ B` to any `x ∈ D` lies
in `D`; the sources ask instead that the closed convex hull of `{x} ∪ B` lie in `D`, which is
stronger), `h_D = diam D` (`Metric.diam`), and `γ = h_D / ρ` is the chunkiness
parameter of `D` relative to `B`. A cut-off function on `B` (`IsCutoffFunction`) is a smooth
`φ ≥ 0` with `tsupport φ = closedBall c ρ` and `∫ φ = 1`; for weak derivatives `g α = D^α u` of
`u` on `D` of every order `|α| ≤ m` (`IsWeakDerivOn`, so each `g α` is fixed up to a null set
and the integral below does not depend on the representatives), the averaged Taylor polynomial
`averagedTaylorPolynomial m c ρ φ g` is
`x ↦ ∫_B (∑_{|α| ≤ m} (x - y)^α / α! · (D^α u)(y)) φ(y) dy`, so `Q^k u` of order `k` and degree
at most `k - 1` is the case `m = k - 1`. The statement is the conjunction of four parts.

1. There is a constant `C₁ = C₁(d, k, p, γ) ∈ (0, ∞)`, so depending on `D` only through its
chunkiness parameter, such that for every such `D` and `B` some cut-off function `φ` on `B`
has: for every `u ∈ W^{k,p}(D)` and every choice of weak derivatives `g` of `u` of orders
`|α| ≤ k - 1`, the averaged Taylor polynomial `Q^k u = averagedTaylorPolynomial (k-1) c ρ φ g`
lies in `P_{k-1}` and satisfies `|u - Q^k u|_{W^{j,p}(D)} ≤ C₁ h_D^{k-j} |u|_{W^{k,p}(D)}` for
every `0 ≤ j ≤ k`. The cut-off function is existentially quantified because the averaged Taylor
polynomial depends on it.

2. Consequently, with a constant `C₂ = C₂(d, k, p, γ, h_D) ∈ (0, ∞)`, written as a function of
the diameter, `inf_{q ∈ P_{k-1}} ‖u - q‖_{W^{k,p}(D)} ≤ C₂ |u|_{W^{k,p}(D)}` for every
`u ∈ W^{k,p}(D)`.

3. With a constant `C₃ = C₃(d, k, p, γ, h_D) ∈ (0, ∞)`, again a function of the diameter: let
`M : ℝ≥0` and let `f : (ℝᵈ → ℝ) → ℝ` be a bounded linear functional or a continuous seminorm on
`W^{k,p}(D)` that annihilates `P_{k-1}` (`IsAnnihilatingBoundedFunctional`: `f` is additive and
homogeneous on `W^{k,p}(D)`, or nonnegative, subadditive and absolutely homogeneous there;
`f q = 0` for `q ∈ P_{k-1}`; and `|f u| ≤ M ‖u‖_{W^{k,p}(D)}` for `u ∈ W^{k,p}(D)`, which also
gives the continuity). Then `|f u| ≤ C₃ M |u|_{W^{k,p}(D)}` for every `u ∈ W^{k,p}(D)`.

4. More generally, for every bounded connected Lipschitz domain `D`
(`IsBoundedLipschitzDomain`, which already gives open and bounded, and `IsConnected`) there is a
constant `C₄ = C₄(d, k, p, D) ∈ (0, ∞)` for which the estimates of parts 2 and 3 hold on `D`.

Sources: [J. H. Bramble and S. R. Hilbert, Estimation of linear functionals on Sobolev spaces
with application to Fourier transforms and spline interpolation, *SIAM J. Numer. Anal.* 7 (1970),
112–124](https://doi.org/10.1137/0707006), Theorem 1 (p. 114) and Theorem 2 (pp. 114–115), for
parts 2, 3 and 4 on a bounded domain with the strong cone property, which a bounded Lipschitz
domain has (the Note on p. 114 records that Morrey's Lemma 2, the only place the hypothesis is
used, is proved for strongly Lipschitz domains); that paper states them for `1 ≤ p < ∞` and for
linear functionals, not for seminorms, and in the norms of its Section 2 (p. 113), where the
`L^p` norm carries a factor `ρ^{-N/p}` and `‖u‖^p_{p,m,R} = ∑_{j ≤ m} ρ^{jp} |u|^p_{p,j,R}` with
`ρ = diam R`, so that Theorem 1 reads `ρ^k |u|_{k,p,R} ≤ inf_{q ∈ P_{k-1}} ‖u + q‖_{k,p,R} ≤
C ρ^k |u|_{k,p,R}` and Theorem 2 reads `|F(u)| ≤ C₁ ρ^k |u|_{k,p,R}`, both with constants
independent of `ρ`; the powers of `h_D` are absorbed into the constants above.
[S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 4, Lemma 4.3.8
(Bramble–Hilbert lemma), pp. 103–104 (not read; unverified), for part 1; of that locator only
the number is corroborated, by Dekel–Leviatan's Section 2, which cites Brenner–Scott's
"Theorem 4.3.8" for this result.
[S. Dekel and D. Leviatan, The Bramble–Hilbert lemma for convex domains, *SIAM J. Math. Anal.*
35 (2004), 1203–1212](https://doi.org/10.1137/S0036141002417589), Section 1 ((1.6) and the
displayed Bramble–Hilbert Lemma) and Section 2 ((2.1), (2.3) and the properties of the cut-off
function, in the notation of Chapter 4 of Brenner–Scott), for the star-shaped form for
`1 ≤ p ≤ ∞`, with the same sum seminorm `|·|_{k,p}` as here, a constant depending on the domain
only through `d` and the chunkiness parameter, and a polynomial of degree at most `k - 1` that
is not required to be the averaged Taylor polynomial; that section defines the chunkiness
parameter through the largest admissible ball rather than through the given `B`, and lists the
properties of the cut-off function as `∫ φ = 1`, `supp φ = B`, smoothness and
`‖φ‖_∞ ≤ ρ^{-d}`, in place of the nonnegativity asked for above. -/
theorem_wanted bramble_hilbert_lemma (d : ℕ) (hd : 1 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (γ : ℝ) :
    (∃ C₁ : ℝ≥0∞, 0 < C₁ ∧ C₁ < ⊤ ∧
      ∀ (D : Set (E d)) (c : E d) (ρ : ℝ), IsOpen D → Bornology.IsBounded D →
        IsStarShapedWithRespectToBall D c ρ → Metric.diam D / ρ = γ →
        ∃ φ : E d → ℝ, IsCutoffFunction c ρ φ ∧
          ∀ u : E d → ℝ, MemSobolevOn k p D u →
            ∀ g : (Fin d → ℕ) → E d → ℝ,
              (∀ α ∈ multiIndices d (k - 1), IsWeakDerivOn D α u (g α)) →
              IsPolynomialOfDegreeLE (k - 1) (averagedTaylorPolynomial (k - 1) c ρ φ g) ∧
                ∀ j ≤ k, sobolevSeminorm j p D (u - averagedTaylorPolynomial (k - 1) c ρ φ g) ≤
                  C₁ * ENNReal.ofReal (Metric.diam D) ^ (k - j) * sobolevSeminorm k p D u) ∧
    (∃ C₂ : ℝ → ℝ≥0∞, (∀ t : ℝ, 0 < C₂ t ∧ C₂ t < ⊤) ∧
      ∀ (D : Set (E d)) (c : E d) (ρ : ℝ), IsOpen D → Bornology.IsBounded D →
        IsStarShapedWithRespectToBall D c ρ → Metric.diam D / ρ = γ →
        ∀ u : E d → ℝ, MemSobolevOn k p D u →
          (⨅ (q : E d → ℝ) (_ : IsPolynomialOfDegreeLE (k - 1) q), sobolevNorm k p D (u - q)) ≤
            C₂ (Metric.diam D) * sobolevSeminorm k p D u) ∧
    (∃ C₃ : ℝ → ℝ≥0∞, (∀ t : ℝ, 0 < C₃ t ∧ C₃ t < ⊤) ∧
      ∀ (D : Set (E d)) (c : E d) (ρ : ℝ), IsOpen D → Bornology.IsBounded D →
        IsStarShapedWithRespectToBall D c ρ → Metric.diam D / ρ = γ →
        ∀ (M : ℝ≥0) (f : (E d → ℝ) → ℝ), IsAnnihilatingBoundedFunctional k p D (k - 1) M f →
          ∀ u : E d → ℝ, MemSobolevOn k p D u →
            ENNReal.ofReal |f u| ≤ C₃ (Metric.diam D) * M * sobolevSeminorm k p D u) ∧
    ∀ D : Set (E d), IsBoundedLipschitzDomain D → IsConnected D →
      ∃ C₄ : ℝ≥0∞, 0 < C₄ ∧ C₄ < ⊤ ∧
        (∀ u : E d → ℝ, MemSobolevOn k p D u →
          (⨅ (q : E d → ℝ) (_ : IsPolynomialOfDegreeLE (k - 1) q), sobolevNorm k p D (u - q)) ≤
            C₄ * sobolevSeminorm k p D u) ∧
        ∀ (M : ℝ≥0) (f : (E d → ℝ) → ℝ), IsAnnihilatingBoundedFunctional k p D (k - 1) M f →
          ∀ u : E d → ℝ, MemSobolevOn k p D u →
            ENNReal.ofReal |f u| ≤ C₄ * M * sobolevSeminorm k p D u

end WantedExt.Analysis.BrambleHilbertWanted
