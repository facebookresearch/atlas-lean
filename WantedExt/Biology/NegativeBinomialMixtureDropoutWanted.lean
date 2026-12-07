/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.NegativeBinomial
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Negative-binomial mixtures with expression-dependent dropout

The hierarchical count and dropout laws determine the observed-data likelihood.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.NegativeBinomialMixtureDropoutWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-- A cell is indexed by its batch and its position within that batch. -/
abbrev Cell (B : ℕ) (n : Fin (B + 1) → ℕ) :=
  (b : Fin (B + 1)) × Fin (n b + 1)

/-- A cell carries one shared type and one true-count/dropout pair per gene. -/
abbrev CellState (K G : ℕ) := Fin (K + 1) × (Fin (G + 1) → ℕ × Bool)

/-- The mean determined by baseline, cell-type, batch and cell-size effects. -/
def expressionMean (α β ν δ : ℝ) : ℝ := Real.exp (α + β + ν + δ)

/-- A true dropout indicator erases the latent count. -/
def observedCount (z : ℕ × Bool) : ℕ := if z.2 then 0 else z.1

/-- The observed gene law is the pushforward of its latent count/dropout law. -/
def observedGeneLaw (Q : Measure (ℕ × Bool)) : Measure ℕ := Q.map observedCount

/-- Draw one cell type, then independent gene pairs conditional on that type. -/
def cellLaw {K G : ℕ} (π : Fin (K + 1) → ℝ)
    (Q : Fin (G + 1) → Fin (K + 1) → Measure (ℕ × Bool)) : Measure (CellState K G) :=
  ∑ k, ENNReal.ofReal (π k) •
    (Measure.dirac k).prod (Measure.pi fun g => Q g k)

/-- Cells are independent; each retains its own shared latent type. -/
def datasetLaw {B K G : ℕ} {n : Fin (B + 1) → ℕ}
    (π : Fin (B + 1) → Fin (K + 1) → ℝ)
    (Q : (b : Fin (B + 1)) → Fin (n b + 1) →
      Fin (G + 1) → Fin (K + 1) → Measure (ℕ × Bool)) :
    Measure (Cell B n → CellState K G) :=
  Measure.pi fun c => cellLaw (π c.1) (Q c.1 c.2)

/-- The observed count array obtained from the latent dataset. -/
def datasetObservation {B K G : ℕ} {n : Fin (B + 1) → ℕ}
    (s : Cell B n → CellState K G) : Cell B n → Fin (G + 1) → ℕ :=
  fun c g => observedCount ((s c).2 g)

/-- **Negative-binomial mixtures with expression-dependent dropout.**
For `B + 1` batches, `K + 1` cell types, `G + 1` genes and `n b + 1` cells in batch `b`,
the type weights are nonnegative and sum to one, the real NB sizes are positive, and
`Q b i g k` has NB count marginal with mean `exp (α g + β g k + ν b g + δ b i)`.
Given true count `x`, its dropout indicator is Bernoulli with probability
`sigmoid (γ₀ b + γ₁ b * x)`. The three reference effects vanish at index zero,
corresponding to the first type, batch and cell in the source's one-based indexing.

The cell construction supplies conditional independence across genes, and the dataset
construction supplies independence across cells, as in the source's sampling model.
The statement identifies the type marginal, recovers each component law when its weight
is positive, states the expression and logit links and `Y = X (1 - Z)`, and gives both
observed gene masses and the observed-data likelihood. Components of weight zero remain
specified by `Q`; their observation formulas still hold without conditioning on a null
cell-type event. The zero mass includes all latent zeros and dropout of positive counts.
The mixture sum is outside the gene product because one type is shared by a cell.

Source: F. Song, G. M. A. Chan and Y. Wei, "Flexible experimental designs for valid
single-cell RNA-sequencing experiments allowing batch effects correction", Nature
Communications 11 (2020), 3274, Methods, equation (1),
https://doi.org/10.1038/s41467-020-16905-2. -/
theorem_wanted negative_binomial_mixture_dropout_likelihood
    (B K G : ℕ) (n : Fin (B + 1) → ℕ)
    (π : Fin (B + 1) → Fin (K + 1) → ℝ)
    (α : Fin (G + 1) → ℝ) (β : Fin (G + 1) → Fin (K + 1) → ℝ)
    (ν φ : Fin (B + 1) → Fin (G + 1) → ℝ)
    (δ : (b : Fin (B + 1)) → Fin (n b + 1) → ℝ)
    (γ₀ γ₁ : Fin (B + 1) → ℝ)
    (Q : (b : Fin (B + 1)) → Fin (n b + 1) →
      Fin (G + 1) → Fin (K + 1) → Measure (ℕ × Bool))
    (hπ_nonneg : ∀ b k, 0 ≤ π b k) (hπ_sum : ∀ b, ∑ k, π b k = 1)
    (hφ : ∀ b g, 0 < φ b g)
    (hβ : ∀ g, β g 0 = 0) (hν : ∀ g, ν 0 g = 0) (hδ : ∀ b, δ b 0 = 0)
    (hQ : ∀ b i g k, IsProbabilityMeasure (Q b i g k))
    (hcount : ∀ b i g k x, (Q b i g k).real {z | z.1 = x} =
      negBinomialReal (φ b g) (expressionMean (α g) (β g k) (ν b g) (δ b i)) x)
    (hdropout : ∀ b i g k x,
      (cond (Q b i g k) {z | z.1 = x}).map Prod.snd =
        bernoulliMeasure true false (unitInterval.sigmoid (γ₀ b + γ₁ b * (x : ℝ))))
    (y : Cell B n → Fin (G + 1) → ℕ) :
    let μ := fun b i g k => expressionMean (α g) (β g k) (ν b g) (δ b i)
    let p := fun b (x : ℕ) => Real.sigmoid (γ₀ b + γ₁ b * (x : ℝ))
    let q := fun b i g k => observedGeneLaw (Q b i g k)
    let C := fun b i => cellLaw (π b) (Q b i)
    let P := datasetLaw π Q
    (∀ b i g k, Real.log (μ b i g k) = α g + β g k + ν b g + δ b i) ∧
    (∀ b x, 0 < p b x ∧ p b x < 1 ∧
      p b x = Real.exp (γ₀ b + γ₁ b * (x : ℝ)) /
        (1 + Real.exp (γ₀ b + γ₁ b * (x : ℝ))) ∧
      Real.log (p b x / (1 - p b x)) = γ₀ b + γ₁ b * (x : ℝ)) ∧
    (∀ z : ℕ × Bool, observedCount z = z.1 * (1 - if z.2 then 1 else 0)) ∧
    (∀ b i, IsProbabilityMeasure (C b i) ∧
      ∀ k, (C b i).real {s | s.1 = k} = π b k ∧
        (0 < π b k → ∀ g,
          (cond (C b i) {s | s.1 = k}).map (fun s => s.2 g) = Q b i g k)) ∧
    (∀ b i g k, (q b i g k).real {0} = negBinomialReal (φ b g) (μ b i g k) 0 +
        ∑' x : ℕ, p b (x + 1) * negBinomialReal (φ b g) (μ b i g k) (x + 1)) ∧
    (∀ b i g k (v : ℕ), 0 < v → (q b i g k).real {v} =
      (1 - p b v) * negBinomialReal (φ b g) (μ b i g k) v) ∧
    IsProbabilityMeasure P ∧
    P.real (datasetObservation ⁻¹' {y}) =
      ∏ b, ∏ i, ∑ k, π b k * ∏ g, (q b i g k).real {y ⟨b, i⟩ g}

end WantedExt.Biology.NegativeBinomialMixtureDropoutWanted
