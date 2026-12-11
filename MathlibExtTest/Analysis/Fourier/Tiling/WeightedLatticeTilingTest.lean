/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.Tiling.WeightedLatticeTiling

/-! Tests for weighted lattice tilings and the containing-lattice theorem. -/

open MeasureTheory
open scoped BigOperators

noncomputable section

private abbrev coordinateBasis := Pi.basisFun ℝ (Fin 1)

private abbrev integerPoints : Submodule ℤ (Fin 1 → ℝ) :=
  Submodule.span ℤ (Set.range coordinateBasis)

private def fundamentalIndicator : (Fin 1 → ℝ) → ℂ :=
  (ZSpan.fundamentalDomain coordinateBasis).indicator (fun _ => 1)

private theorem integrable_indicator : Integrable fundamentalIndicator volume := by
  classical
  apply (integrable_indicator_iff (ZSpan.fundamentalDomain_measurableSet coordinateBasis)).2
  exact integrableOn_const (by rw [ZSpan.volume_fundamentalDomain]; exact ENNReal.ofReal_ne_top)

-- Each translate family contributes one occurrence for every point, including boundary points.
private theorem hasSum_two_translated_lattices (z : Fin 2 → Fin 1 → ℝ) (x : Fin 1 → ℝ) :
    HasSum (fun p : (_ : Fin 2) × integerPoints => fundamentalIndicator (x - (p.2 + z p.1)))
      (2 : ℂ) := by
  classical
  have hmem (j : Fin 2) (l : integerPoints) :
      x - (l + z j) ∈ ZSpan.fundamentalDomain coordinateBasis ↔
        l = ZSpan.floor coordinateBasis (x - z j) := by
    have h := ZSpan.vadd_mem_fundamentalDomain coordinateBasis (-l) (x - z j)
    have he : -l +ᵥ (x - z j) = x - (l + z j) := by
      change -(l : Fin 1 → ℝ) + (x - z j) = _
      abel
    rwa [he, neg_inj] at h
  have hfamily (j : Fin 2) :
      HasSum (fun l : integerPoints => fundamentalIndicator (x - (l + z j))) (1 : ℂ) := by
    simpa only [fundamentalIndicator, Set.indicator_apply, hmem] using
      hasSum_ite_eq (ZSpan.floor coordinateBasis (x - z j)) (1 : ℂ)
  have htotal : HasSum (fun _ : Fin 2 => (1 : ℂ)) (2 : ℂ) := by
    simpa using hasSum_fintype (fun _ : Fin 2 => (1 : ℂ))
  refine htotal.sigma_of_hasSum hfamily (summable_of_hasFiniteSupport ?_)
  let witness (j : Fin 2) : (j : Fin 2) × integerPoints :=
    ⟨j, ZSpan.floor coordinateBasis (x - z j)⟩
  refine (Set.finite_range witness).subset ?_
  rintro ⟨j, l⟩ hl
  have he : x - (l + z j) ∈ ZSpan.fundamentalDomain coordinateBasis := by
    by_contra hn
    exact hl (Set.indicator_of_notMem hn _)
  exact ⟨j, congrArg (Sigma.mk j) ((hmem j l).mp he).symm⟩

-- A nonzero one-dimensional tiling by two shifted copies of the standard integer lattice.
-- The client reindexes the occurrences and uses the refinement to include all original points.
example (z : Fin 2 → Fin 1 → ℝ) :
    ∃ L' : Submodule ℤ (Fin 1 → ℝ),
      ∃ hd : DiscreteTopology L', letI := hd
      IsZLattice ℝ L' ∧ IsWeightedTiling fundamentalIndicator (fun l : L' => (l : Fin 1 → ℝ)) ∧
        ∀ x ∈ integerPoints, x ∈ L' := by
  let L (_ : Fin 2) := integerPoints
  let v : ((j : Fin 2) × L j) → Fin 1 → ℝ := fun p => (p.2 : Fin 1 → ℝ) + z p.1
  let e : (Fin 2 × integerPoints) ≃ ((j : Fin 2) × L j) :=
    (Equiv.sigmaEquivProd (Fin 2) integerPoints).symm
  have hreindexed : IsWeightedTiling fundamentalIndicator (v ∘ e) := by
    refine ⟨2, Filter.Eventually.of_forall fun x => ?_⟩
    simp only [Complex.ofReal_ofNat]
    exact e.hasSum_iff.mpr (hasSum_two_translated_lattices z x)
  have htile := (IsWeightedTiling.comp_equiv_iff e).mp hreindexed
  have hl (j : Fin 2) : ∃ hd : DiscreteTopology (L j), letI := hd; IsZLattice ℝ (L j) :=
    ⟨inferInstanceAs (DiscreteTopology integerPoints), inferInstanceAs (IsZLattice ℝ integerPoints)⟩
  obtain ⟨L', hd, hspan, hle, ht⟩ :=
    htile.exists_containing_lattice_tiling integrable_indicator L hl z 0
  exact ⟨L', hd, hspan, ht, fun _ hx => hle hx⟩

-- An infinite family of repeated translations cannot tile a nonzero constant.
-- The same definition accepts the finite family in the client because each sum converges.
example : ¬IsWeightedTiling (fun _ : Fin 0 → ℝ => (1 : ℂ)) (fun _ : ℕ => 0) := by
  rintro ⟨w, hw⟩
  obtain ⟨x, hx⟩ := hw.exists
  exact one_ne_zero ((summable_const_iff (1 : ℂ)).mp hx.summable)

end
