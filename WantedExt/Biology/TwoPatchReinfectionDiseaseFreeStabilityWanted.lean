/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public noncomputable section

namespace WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted

open Filter Topology
open scoped Matrix

def R0u (βu μu γu : ℝ) : ℝ := βu / (μu + γu)

def R0r (βr μr γr : ℝ) : ℝ := βr / (μr + γr)

def field (μu μr βu βr γu γr ρu ρr δur δru : ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![μu * (x 0 + x 1 + x 2) - βu * (x 1 / (x 0 + x 1 + x 2)) * x 0 - μu * x 0 +
      δru * x 3 - δur * x 0,
    βu * (x 1 / (x 0 + x 1 + x 2)) * x 0 - (μu + γu) * x 1 +
      ρu * (x 1 / (x 0 + x 1 + x 2)) * x 2 + δru * x 4 - δur * x 1,
    γu * x 1 - ρu * (x 1 / (x 0 + x 1 + x 2)) * x 2 - μu * x 2 +
      δru * x 5 - δur * x 2,
    μr * (x 3 + x 4 + x 5) - βr * (x 4 / (x 3 + x 4 + x 5)) * x 3 - μr * x 3 +
      δur * x 0 - δru * x 3,
    βr * (x 4 / (x 3 + x 4 + x 5)) * x 3 - (μr + γr) * x 4 +
      ρr * (x 4 / (x 3 + x 4 + x 5)) * x 5 + δur * x 1 - δru * x 4,
    γr * x 4 - ρr * (x 4 / (x 3 + x 4 + x 5)) * x 5 - μr * x 5 +
      δur * x 2 - δru * x 5]

def diseaseFree (SuStar SrStar : ℝ) : Fin 6 → ℝ :=
  ![SuStar, 0, 0, SrStar, 0, 0]

/-- **Disease-free stability of the two-patch reinfection model.** For the urban–rural
`S–I–S̃` model with nonlinear reinfection and constant movement, with local reproduction
numbers `R0u = βu / (μu + γu)` and `R0r = βr / (μr + γr)`, if
`R0u < 1 + δur / (μu + γu)`, `R0r < 1 + δru / (μr + γr)` and
`(δur / (μu + γu)) * (δru / (μr + γr)) <
(R0u - 1 - δur / (μu + γu)) * (R0r - 1 - δru / (μr + γr))`,
then the disease-free steady state `(Su*, 0, 0, Sr*, 0, 0)` is Lyapunov stable and
attracts forward integral curves starting from nearby nonnegative states with the same
total population `Su* + Sr*`. Moreover, `R0u < 1` and `R0r < 1` imply the three
inequalities, so the subcritical case is stable; the inequalities can also hold when
one local reproduction number exceeds `1`, so movement can eliminate a disease that
would persist in an isolated patch.

Positivity of the birth/death and recovery rates, nonnegativity of the transmission and
reinfection rates, positive movement in both directions, positive steady-state
susceptibles and the movement balance `δur * Su* = δru * Sr*` are the source's
standing conditions, made explicit here. Total population is conserved, so stability is
stated within the feasible region of nonnegative states with total `Su* + Sr*`;
stability and attraction are conditional on forward integral curves.

Sources: J. G. Calvo, A. Hernández, M. A. Porter and F. Sanchez,
"A two-patch epidemic model with nonlinear reinfection", arXiv:1907.08887 (2019),
Section 2 and Lemma 3.1 (Section 3.1),
https://doi.org/10.48550/arXiv.1907.08887. -/
theorem_wanted diseaseFree_locallyAsymptoticallyStable
    (μu μr βu βr γu γr ρu ρr δur δru SuStar SrStar : ℝ)
    (hμu : 0 < μu) (hμr : 0 < μr)
    (hγu : 0 < γu) (hγr : 0 < γr)
    (hβu : 0 ≤ βu) (hβr : 0 ≤ βr)
    (hρu : 0 ≤ ρu) (hρr : 0 ≤ ρr)
    (hδur : 0 < δur) (hδru : 0 < δru)
    (hSu : 0 < SuStar) (hSr : 0 < SrStar)
    (hbal : δur * SuStar = δru * SrStar) :
    ((R0u βu μu γu < 1 + δur / (μu + γu) ∧
      R0r βr μr γr < 1 + δru / (μr + γr) ∧
      (δur / (μu + γu)) * (δru / (μr + γr)) <
        (R0u βu μu γu - 1 - δur / (μu + γu)) *
          (R0r βr μr γr - 1 - δru / (μr + γr))) →
      ((∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 6 → ℝ,
        IsIntegralCurveOn x
          (fun _ => field μu μr βu βr γu γr ρu ρr δur δru) (Set.Ici 0) →
        (∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = SuStar + SrStar →
        dist (x 0) (diseaseFree SuStar SrStar) < δ →
        ∀ t, 0 ≤ t → dist (x t) (diseaseFree SuStar SrStar) < ε) ∧
      ∃ δ > 0, ∀ x : ℝ → Fin 6 → ℝ,
        IsIntegralCurveOn x
          (fun _ => field μu μr βu βr γu γr ρu ρr δur δru) (Set.Ici 0) →
        (∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = SuStar + SrStar →
        dist (x 0) (diseaseFree SuStar SrStar) < δ →
        Tendsto x atTop (𝓝 (diseaseFree SuStar SrStar)))) ∧
    ((R0u βu μu γu < 1 ∧ R0r βr μr γr < 1) →
      (R0u βu μu γu < 1 + δur / (μu + γu) ∧
        R0r βr μr γr < 1 + δru / (μr + γr) ∧
        (δur / (μu + γu)) * (δru / (μr + γr)) <
          (R0u βu μu γu - 1 - δur / (μu + γu)) *
            (R0r βr μr γr - 1 - δru / (μr + γr))))

end WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted
