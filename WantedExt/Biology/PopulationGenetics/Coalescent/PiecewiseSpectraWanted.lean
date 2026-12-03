/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
public import MathlibExt.AlgebraicGeometry.SemialgebraicSets
public import Mathlib.Analysis.Convex.Intrinsic

/-!
# Geometry of spectra of piecewise-constant histories

The image sets use the actual first-coalescence integral and the fixed block-count transform.
Real dimension here is the greatest number of coordinates onto which the set projects with
nonempty interior, not the dimension of its affine span. No smoothness is asserted.

Source: Z. Rosen, A. Bhaskar, S. Roch and Y. S. Song, *Geometry of the sample frequency
spectrum and the perils of demographic inference*, Genetics 210 (2018), 665–682,
doi:10.1534/genetics.118.300733, Propositions 1–6, Theorem 8 and Appendix, Lemma 9.
-/

@[expose] public noncomputable section

namespace MathlibExt.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra

open VariableSFS MeasureTheory

/-- With two epochs the constant-history point belongs to the image, as do the relative
interiors of two hulls. Their limiting boundary curves are not included wholesale. -/
theorem_wanted normalized_coal_four_two : normalize '' coalSet 4 2 =
    {(![2 / 3, 2 / 9, 1 / 9] : Fin 3 → ℝ)} ∪
      intrinsicInterior ℝ (convexHull ℝ ((fun t : ℝ => normalize ![6, 2 * t ^ 2, t ^ 5]) ''
        Set.Ioo 0 1)) ∪ intrinsicInterior ℝ (convexHull ℝ ((fun t : ℝ =>
          normalize ![6, 2 * (∑ j ∈ Finset.range 3, t ^ j), ∑ j ∈ Finset.range 6, t ^ j]) ''
            Set.Ioo 0 1))

/-- Starting at three epochs the four-lineage image is exactly the relative interior of
the hull of the open-parameter curve. Its Euclidean closure includes unattained points. -/
theorem_wanted normalized_coal_four {k : ℕ} (hk : 3 ≤ k) :
    normalize '' coalSet 4 k = intrinsicInterior ℝ (convexHull ℝ
      ((fun t : ℝ => normalize ![1, t ^ 2, t ^ 5]) '' Set.Ioo 0 1))

/-- In the two-epoch four-lineage slice the constant-size point is the exception: it is an
attained relative boundary point. Every other relative boundary point is unattained. -/
theorem_wanted attained_boundary_four_two :
    (normalize '' coalSet 4 2) ∩ intrinsicFrontier ℝ (normalize '' coalSet 4 2) =
      {(![2 / 3, 2 / 9, 1 / 9] : Fin 3 → ℝ)}

/-- All four image sets are finite Boolean combinations of real polynomial sign conditions. -/
theorem_wanted images_semialgebraic {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) :
    TauCeti.IsSemialgebraic (coalSet n k) ∧ TauCeti.IsSemialgebraic (spectrumSet n k) ∧
    TauCeti.IsSemialgebraic (normalize '' coalSet n k) ∧
    TauCeti.IsSemialgebraic (normalize '' spectrumSet n k)

/-- Exact semialgebraic dimension, expressed by its coordinate-projection criterion:
projection onto `r` distinct coordinates can have interior exactly up to the indicated bound.
In particular a single epoch and a two-lineage sample both give dimension zero. -/
theorem_wanted normalized_dimension {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (r : ℕ) :
    (∃ e : Fin r ↪ Fin (n - 1),
      (interior ((fun v : Fin (n - 1) → ℝ => v ∘ e) '' (normalize '' coalSet n k))).Nonempty) ↔
      r ≤ min (2 * k - 2) (n - 2)

/-- The dimension increase forces strict inclusion up to, but not necessarily beyond,
the ceiling of half the sample size. -/
theorem_wanted coalSet_strict_growth {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (hlt : k < (n + 1) / 2) : coalSet n k ⊂ coalSet n (k + 1)

/-- The least epoch count sufficient for every finite-epoch spectrum lies between
`⌈n/2⌉` and `2n−1`. Saturation is equality of attainable images, not equality of closures. -/
theorem_wanted finite_epoch_saturation {n : ℕ} (hn : 2 ≤ n) :
    ∃ κ : ℕ, IsLeast {l : ℕ | 0 < l ∧ ∀ q, 0 < q → spectrumSet n q ⊆ spectrumSet n l} κ ∧
      (n + 1) / 2 ≤ κ ∧ κ ≤ 2 * n - 1

/-- For `2 ≤ k < κ`, where `κ` is the least saturating epoch count, the spectrum image
is nonconvex (Theorem 8). No conclusion about convexity at or beyond `κ` is needed here. -/
theorem_wanted spectrum_nonconvex_before_saturation {n k κ : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hκ : IsLeast {l : ℕ | 0 < l ∧ ∀ q, 0 < q → spectrumSet n q ⊆ spectrumSet n l} κ)
    (hlt : k < κ) : ¬ Convex ℝ (spectrumSet n k)

/-- Finite-mean formulation of the arbitrary-history consequence following Theorem 8.
The clock is locally integrable and pair survival has a finite integral: this excludes
using a totalized divergent integral as a finite expected time. The conclusion requests
an actual representative, not approximation by representatives. -/
theorem_wanted general_spectrum_realization {n : ℕ} (hn : 2 ≤ n) (η : ℝ → ℝ)
    (hmeas : Measurable η) (hpos : ∀ t, 0 ≤ t → 0 < η t)
    (hclock : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => (η s)⁻¹) volume 0 t)
    (hmean : IntegrableOn (fun t => Real.exp (-cumRate η t)) (Set.Ioi 0)) :
    occupationSpectrum n η ∈ spectrumSet n (2 * n - 1)

/-- Lemma 9 in affine coordinates over the complex numbers. With `k ≥ 2`, the join uses
`k−1` curve points, hence the `(k−2)`-nd secant. This span formulation includes the degenerate
projective-point case `n = 2` and does not require a secant of negative order at `k = 1`. -/
theorem_wanted coal_zariski_closure {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ
      ((fun v : Fin (n - 1) → ℝ => fun i => (v i : ℂ)) '' coalSet n k)) =
        monomialJoinCone n (k - 1)

end MathlibExt.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
