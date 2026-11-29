/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.GenealogicalFStatistics

/-!
# Tests for the genealogical interpretation of the f4 statistic

The hypotheses hold on the canonical space of mutation configurations, and the statements are
checked on a single site whose tree of four samples has topology `xu|yv` with an internal branch
of three generations, and on the sister topology `xy|uv`, where `f4` vanishes in expectation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace MathlibExtTest.Biology.PopulationGenetics.Coalescent.GenealogicalFStatistics

open MathlibExt.Biology.PopulationGenetics.Coalescent.GenealogicalFStatistics

/-! ### The canonical model -/

section Canonical

variable {S A L : Type*} [Fintype A] [Fintype L] (inh : S → A → L → Prop)
  [∀ x a ℓ, Decidable (inh x a ℓ)] (μ : L → ℝ≥0)

/-- The theorem applies to the canonical space of mutation configurations, with the product of
the Poisson laws as probability measure: its hypotheses are satisfiable. -/
example {X Y U V : Finset S} (hX : X.Nonempty) (hY : Y.Nonempty) (hU : U.Nonempty)
    (hV : V.Nonempty) :
    ∫ n, infiniteSitesF4 inh n X Y U V ∂(Measure.pi fun i : A × L => poissonMeasure (μ i.2)) =
      (Fintype.card L : ℝ)⁻¹ * ∑ ℓ, ∑ a, (μ ℓ : ℝ) *
        ((inheritedFraction inh X a ℓ - inheritedFraction inh Y a ℓ) *
          (inheritedFraction inh U a ℓ - inheritedFraction inh V a ℓ)) :=
  (genealogical_interpretation_infiniteSitesF4 (N := id) HasLaw.id hX hY hU hV).1

/-- Campbell's formula with `φ = 1`: the expected number of mutations is `|A| ∑_ℓ μ(ℓ)`. -/
example : ∫ n, ∫ _, (1 : ℝ) ∂mutationMeasure n
    ∂(Measure.pi fun i : A × L => poissonMeasure (μ i.2)) =
      Fintype.card A * ∑ ℓ, (μ ℓ : ℝ) := by
  refine (integral_integral_mutationMeasure (N := id) HasLaw.id (fun _ => (1 : ℝ))).trans ?_
  simp [mul_sum]

/-- Campbell's formula with `φ = 1`: the number of mutations has variance `|A| ∑_ℓ μ(ℓ)`. -/
example : Var[fun n => ∫ _, (1 : ℝ) ∂mutationMeasure n;
    Measure.pi fun i : A × L => poissonMeasure (μ i.2)] = Fintype.card A * ∑ ℓ, (μ ℓ : ℝ) := by
  refine (variance_integral_mutationMeasure (N := id) HasLaw.id (fun _ => (1 : ℝ))).trans ?_
  simp [mul_sum]

/-- With no mutations, `f4 = 0`. -/
example (X Y U V : Finset S) : infiniteSitesF4 inh (fun _ : A × L => 0) X Y U V = 0 := by
  simp [infiniteSitesF4_eq_sum]

/-- `F_X` of a single sample is the indicator of inheritance. -/
example (x : S) (a : A) (ℓ : L) :
    inheritedFraction inh {x} a ℓ = if inh x a ℓ then 1 else 0 := by
  by_cases h : inh x a ℓ <;> simp [inheritedFraction, filter_singleton, h]

end Canonical

/-! ### A quartet tree at one site

Samples `x = 0`, `y = 1`, `u = 2`, `v = 3`, one site, and eight ancestral chromosomes: one on each
leaf branch, two on the branch above the most recent common ancestor of `x` and `u`, one above
that of `y` and `v`, and one above the root of the four. The unrooted tree has topology `xu|yv`
and an internal branch of three generations. -/

section Quartet

/-- The samples (among `0, 1, 2, 3`) that inherit from each ancestral chromosome. -/
def quartetClade : Fin 8 → Finset (Fin 4) :=
  ![{0}, {1}, {2}, {3}, {0, 2}, {0, 2}, {1, 3}, {0, 1, 2, 3}]

/-- Inheritance in the quartet tree at its single site. -/
def quartetInh (x : Fin 4) (a : Fin 8) (_ : Unit) : Prop := x ∈ quartetClade a

instance : ∀ x a ℓ, Decidable (quartetInh x a ℓ) := fun x a _ =>
  inferInstanceAs (Decidable (x ∈ quartetClade a))

/-- `S_{xu|yv} = 3`: the internal branch has three generations. -/
example : internalBranchLength quartetInh 0 2 1 3 () = 3 := by decide

/-- `S_{xv|yu} = 0` and `S_{xy|uv} = 0`: the discordant topologies have no internal branch. -/
example : internalBranchLength quartetInh 0 3 1 2 () = 0 ∧
    internalBranchLength quartetInh 0 1 2 3 () = 0 := by decide

/-- The tree's inheritance is laminar, so one of the two discordant lengths vanishes. -/
example : internalBranchLength quartetInh 0 2 1 3 () = 0 ∨
    internalBranchLength quartetInh 0 3 1 2 () = 0 :=
  internalBranchLength_eq_zero_or () (by decide) 0 1 2 3

/-- One mutation on the branch above `x` and `u` gives `f4(x, y; u, v) = 1`. -/
example : infiniteSitesF4 quartetInh (fun i => if i.1 = 4 then 1 else 0)
    {0} {1} {2} {3} = 1 := by
  rw [infiniteSitesF4_eq_sum]
  simp [inheritedFraction, quartetInh, quartetClade, filter_singleton]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : Ω → Fin 8 × Unit → ℕ}
  {μ : Unit → ℝ≥0}

/-- `E[f4(x, y; u, v)] = 3 μ`: the mutation rate times the internal branch length. -/
example (hN : HasLaw N (Measure.pi fun i : Fin 8 × Unit => poissonMeasure (μ i.2)) P) :
    ∫ ω, infiniteSitesF4 quartetInh (N ω) {0} {1} {2} {3} ∂P = 3 * μ () := by
  have h1 : internalBranchLength quartetInh 0 2 1 3 () = 3 := by decide
  have h2 : internalBranchLength quartetInh 0 3 1 2 () = 0 := by decide
  rw [integral_infiniteSitesF4_eq_internalBranchLength hN (singleton_nonempty _)
    (singleton_nonempty _) (singleton_nonempty _) (singleton_nonempty _)]
  simp [h1, h2]
  ring

/-- `Var[f4(x, y; u, v)] ≤ 3 μ`. -/
example (hN : HasLaw N (Measure.pi fun i : Fin 8 × Unit => poissonMeasure (μ i.2)) P) :
    Var[fun ω => infiniteSitesF4 quartetInh (N ω) {0} {1} {2} {3}; P] ≤ 3 * μ () := by
  have h1 : internalBranchLength quartetInh 0 2 1 3 () = 3 := by decide
  have h2 : internalBranchLength quartetInh 0 3 1 2 () = 0 := by decide
  refine (variance_infiniteSitesF4_le hN (singleton_nonempty _) (singleton_nonempty _)
    (singleton_nonempty _) (singleton_nonempty _)).trans_eq ?_
  simp [h1, h2]
  ring

/-- With the samples relabelled so that `x` and `y` are sisters (topology `xy|uv`), both
discordant lengths vanish and `E[f4(x, y; u, v)] = 0`. -/
example (hN : HasLaw N (Measure.pi fun i : Fin 8 × Unit => poissonMeasure (μ i.2)) P) :
    ∫ ω, infiniteSitesF4 quartetInh (N ω) {0} {2} {1} {3} ∂P = 0 := by
  refine integral_infiniteSitesF4_eq_zero hN (singleton_nonempty _) (singleton_nonempty _)
    (singleton_nonempty _) (singleton_nonempty _) ?_
  simp only [mem_singleton, forall_eq]
  have h1 : internalBranchLength quartetInh 0 1 2 3 () = 0 := by decide
  have h2 : internalBranchLength quartetInh 0 3 2 1 () = 0 := by decide
  simp [h1, h2]

/-- With at most one mutation at the site, the infinite-sites `f4` is the per-site formula in
the allele frequencies. -/
example : infiniteSitesF4 quartetInh (fun i => if i.1 = 4 then 1 else 0) {0} {1} {2} {3} =
    (Fintype.card Unit : ℝ)⁻¹ * ∑ ℓ,
      (alleleFreq quartetInh (fun i => if i.1 = 4 then 1 else 0) {0} ℓ -
          alleleFreq quartetInh (fun i => if i.1 = 4 then 1 else 0) {1} ℓ) *
        (alleleFreq quartetInh (fun i => if i.1 = 4 then 1 else 0) {2} ℓ -
          alleleFreq quartetInh (fun i => if i.1 = 4 then 1 else 0) {3} ℓ) :=
  infiniteSitesF4_eq_sum_alleleFreq _ (fun ℓ => by cases ℓ; decide) _ _ _ _

end Quartet

end MathlibExtTest.Biology.PopulationGenetics.Coalescent.GenealogicalFStatistics
