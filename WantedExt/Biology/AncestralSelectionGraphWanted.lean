/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.AncestralSelectionGraph
public import Domains.Biology.PopulationGenetics.MoranGraphicalRepresentation
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-!
# Ancestral selection graph of a sample

The backward-in-time random graph of potential ancestral lines in the diffusion
limit of the two-type Moran model with selection and mutation.
-/

@[expose] public section

namespace WantedExt.Biology.AncestralSelectionGraphWanted

open Domains.Biology.PopulationGenetics.AncestralSelectionGraph
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- **Existence of the ancestral selection graph law of a sample.**
For a sample of `n ≥ 1` individuals, scaled selection coefficient `σ ≥ 0`, scaled mutation rate
`ϑ ≥ 0`, and mutation probabilities `ν` summing to one, there is a backward graphical law,
independent of types, for the random graph of their potential ancestral lines. It starts with
one line per sampled individual; while `k` lines are active, each line branches at rate `σ` into
its incoming and continuing branches, each unordered pair coalesces at rate `1`, and each line
receives mutation marks to types `0` and `1` at rates `ϑ * ν 0` and `ϑ * ν 1` without changing
the lines, all through independent competing clocks. Backward times are positive and strictly
increasing, with finitely many events in every bounded interval. Once frozen (a single line with
`σ = ϑ = 0`), idle filler events continue at rate `1` so streams stay total; they carry no graph
information. Time is in the units in which a pair of lines coalesces at rate `1`; backward time
is measured from the sampling moment. The joint law of each finite prefix of event kinds and
holding times is the product of the normalized jump probabilities with independent exponential
holding-time laws, which is the competing-clock construction above.

Source: E. Baake and A. Wakolbinger, "Lines of descent under selection", J. Stat. Phys. 172
(2018), 156–174, https://doi.org/10.1007/s10955-017-1921-9, Section 3; section numbering as
in arXiv:1710.08209v1, pp. 7–8. The graph is due to S. M. Krone and C. Neuhauser, "Ancestral
processes with selection", Theoret. Population Biol. 51 (1997), 210–237,
https://doi.org/10.1006/tpbi.1997.1299. See also R. Durrett, "Probability Models for DNA
Sequence Evolution", 2nd ed., Springer (2008), https://doi.org/10.1007/978-0-387-78168-6,
§6.1.4, pp. 199–200. -/
public theorem_wanted ancestralSelectionGraph (n : ℕ) (hn : 1 ≤ n) (σ ϑ : ℝ≥0)
    (ν : Fin 2 → ℝ≥0) (hν_le : ∀ a, ν a ≤ 1) (hν_sum : ν 0 + ν 1 = 1) :
    ∃ G : Measure ASGStream, IsProbabilityMeasure G ∧
      (∀ᵐ g ∂G, 0 < (g 0).1 ∧ StrictMono (fun k => (g k).1) ∧
        ∀ t : ℝ≥0, {k : ℕ | (g k).1 ≤ t}.Finite) ∧
      ∀ m : ℕ, ∀ κ : Fin m → ASGChannel, ∀ t : Fin m → ℝ≥0,
        G {g | (∀ i : Fin m, (g i.val).2 = κ i) ∧
            ∀ i : Fin m, asgHolding g i.val ≤ t i} =
          ENNReal.ofReal
            ((∏ j : Fin m, (asgJumpProb σ ϑ ν
              (asgPrefixStateBefore n m κ j.castSucc) (κ j) : ℝ)) *
              ∏ j : Fin m, (1 - Real.exp (-((asgStepRate σ ϑ
                (asgPrefixStateBefore n m κ j.castSucc) : ℝ) * (t j : ℝ)))))

end WantedExt.Biology.AncestralSelectionGraphWanted
