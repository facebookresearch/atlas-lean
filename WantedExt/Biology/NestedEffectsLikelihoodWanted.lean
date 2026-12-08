/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

/-! # P-value mixture likelihood of a nested effects model -/

@[expose] public section

namespace WantedExt.Biology.NestedEffectsLikelihoodWanted

open scoped BigOperators

abbrev Network (n : ℕ) := Fin n → Fin n → Bool

abbrev Attachments (n m : ℕ) := Fin m → Fin n

abbrev AttachmentPrior (n m : ℕ) := Network n → Fin m → Fin n → ℝ

/-- Positive-length transitive closure; self-reachability does not add a raw diagonal edge. -/
noncomputable def closure {n : ℕ} (Φ : Network n) : Network n := by
  classical
  exact fun k j => decide (Relation.TransGen (fun a b => Φ a b = true) k j)

def Predicts {n : ℕ} (Φ : Network n) (k j : Fin n) : Prop :=
  Relation.ReflTransGen (fun a b => Φ a b = true) k j

def ClosureInvariant {n m : ℕ} (w : AttachmentPrior n m) : Prop :=
  ∀ Φ Ψ, closure Φ = closure Ψ → w Φ = w Ψ

noncomputable def effectDensity (π β p : ℝ) : ℝ :=
  π + (1 - π) * ProbabilityTheory.betaPDFReal 1 β p

noncomputable def observationDensity {n : ℕ} (Φ : Network n)
    (π β : Fin n → ℝ) (k j : Fin n) (p : ℝ) : ℝ := by
  classical
  exact if Predicts Φ k j then effectDensity (π k) (β k) p else 1

/-- The joint density factors over independent attachments, rows, and knockdowns. -/
noncomputable def jointDensity {n m : ℕ} (D : Fin m → Fin n → ℝ)
    (π β : Fin n → ℝ) (w : AttachmentPrior n m) (Φ : Network n)
    (θ : Attachments n m) : ℝ :=
  (∏ i, w Φ i (θ i)) *
    ∏ i, ∏ k, observationDensity Φ π β k (θ i) (D i k)

noncomputable def marginalDensity {n m : ℕ} (D : Fin m → Fin n → ℝ)
    (π β : Fin n → ℝ) (w : AttachmentPrior n m) (Φ : Network n) : ℝ :=
  ∑ θ : Attachments n m, jointDensity D π β w Φ θ

noncomputable def likelihood {n m : ℕ} (D : Fin m → Fin n → ℝ)
    (π β : Fin n → ℝ) (w : AttachmentPrior n m) (Φ : Network n) : ℝ :=
  ∏ i, ∑ j, w Φ i j * ∏ k, observationDensity Φ π β k j (D i k)

def edgeValue (e : Bool) : ℝ := if e then 1 else 0

noncomputable def edgePenalty {n : ℕ} (Φ : Network n)
    (belief : Fin n → Fin n → ℝ) : ℝ :=
  ∑ a, ∑ b, |edgeValue (Φ a b) - belief a b|

/-- Unnormalized independent Laplace edge factors, restricted to binary edges. -/
noncomputable def graphPrior {n : ℕ} (lam : ℝ)
    (belief : Fin n → Fin n → ℝ) (Φ : Network n) : ℝ :=
  ∏ a, ∏ b, Real.exp (-lam * |edgeValue (Φ a b) - belief a b|)

noncomputable def evidence {n m : ℕ} (D : Fin m → Fin n → ℝ)
    (π β : Fin n → ℝ) (w : AttachmentPrior n m) (lam : ℝ)
    (belief : Fin n → Fin n → ℝ) : ℝ :=
  ∑ Φ : Network n, marginalDensity D π β w Φ * graphPrior lam belief Φ

noncomputable def posteriorWithPrior {n m : ℕ} (D : Fin m → Fin n → ℝ)
    (π β : Fin n → ℝ) (w : AttachmentPrior n m)
    (prior : Network n → ℝ) (Φ : Network n) : ℝ :=
  marginalDensity D π β w Φ * prior Φ /
    ∑ Ψ : Network n, marginalDensity D π β w Ψ * prior Ψ

noncomputable def posterior {n m : ℕ} (D : Fin m → Fin n → ℝ)
    (π β : Fin n → ℝ) (w : AttachmentPrior n m) (lam : ℝ)
    (belief : Fin n → Fin n → ℝ) (Φ : Network n) : ℝ :=
  posteriorWithPrior D π β w (graphPrior lam belief) Φ

def chain : Network 3 :=
  fun a b => decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2))

def shortcut : Network 3 :=
  fun a b => decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2))

/-- Attachment prior on three S-genes and one E-gene: the E-gene is attached to S-gene `0` with
weight one under the network `chain`, and to S-gene `2` with weight one under every other network.
-/
noncomputable def rawAttachmentPrior : AttachmentPrior 3 1 := by
  classical
  exact fun Φ _ j => if j = (if Φ = chain then 0 else 2) then 1 else 0

/-- The proposition collecting the three-gene chain example. Take one E-gene, every p-value `1/4`,
`π = 0`, `β = 3`, edge beliefs equal to the edges of `chain` (`0 → 1 → 2`) and `r = 27/16`. The
closure of `chain` is `shortcut` (`chain` with `0 → 2` added), which is its own closure and differs
from `chain`; `rawAttachmentPrior` is nonnegative, sums to one over S-genes and is not
closure-invariant; the alternative density at `1/4` is `r`; under `rawAttachmentPrior`, `chain` has
likelihood `r` and `shortcut` likelihood `r ^ 3`, with `r < r ^ 3`, and for every `lam > 2 * log r`
the log posterior of `shortcut` is below that of `chain`, `chain` is not transitively closed, and
`chain` maximizes the posterior; under the uniform attachment prior `1/3`, `chain` and `shortcut`
both have likelihood `(r + r ^ 2 + r ^ 3) / 3`, and for every `lam > 2 * log r` the log posterior of
`shortcut` is below that of `chain` and `chain` maximizes the posterior. Indices `0,1,2` represent
the three signaling genes. -/
noncomputable def RawGraphCounterexample : Prop :=
  let D : Fin 1 → Fin 3 → ℝ := fun _ _ => 1 / 4
  let π : Fin 3 → ℝ := fun _ => 0
  let β : Fin 3 → ℝ := fun _ => 3
  let belief : Fin 3 → Fin 3 → ℝ := fun a b => edgeValue (chain a b)
  let r : ℝ := 27 / 16
  let uniform : AttachmentPrior 3 1 := fun _ _ _ => 1 / 3
  closure chain = shortcut ∧ closure shortcut = shortcut ∧ chain ≠ shortcut ∧
    (∀ Φ i j, 0 ≤ rawAttachmentPrior Φ i j) ∧
    (∀ Φ i, ∑ j, rawAttachmentPrior Φ i j = 1) ∧
    ¬ ClosureInvariant rawAttachmentPrior ∧
    effectDensity 0 3 (1 / 4) = r ∧
    likelihood D π β rawAttachmentPrior chain = r ∧
    likelihood D π β rawAttachmentPrior shortcut = r ^ 3 ∧
    r < r ^ 3 ∧
    (∀ lam : ℝ, 2 * Real.log r < lam →
      Real.log (posterior D π β rawAttachmentPrior lam belief shortcut) <
        Real.log (posterior D π β rawAttachmentPrior lam belief chain) ∧
      closure chain ≠ chain ∧
      ∀ Φ, posterior D π β rawAttachmentPrior lam belief Φ ≤
        posterior D π β rawAttachmentPrior lam belief chain) ∧
    likelihood D π β uniform chain = (r + r ^ 2 + r ^ 3) / 3 ∧
    likelihood D π β uniform shortcut = (r + r ^ 2 + r ^ 3) / 3 ∧
    (∀ lam : ℝ, 2 * Real.log r < lam →
      Real.log (posterior D π β uniform lam belief shortcut) <
        Real.log (posterior D π β uniform lam belief chain) ∧
      ∀ Φ, posterior D π β uniform lam belief Φ ≤
        posterior D π β uniform lam belief chain)

/-- Marginalizing exactly-one signaling-gene attachments in a nested effects model gives
the product of row-wise mixtures of independent knockdown densities. Knockdown `k` affects
an E-gene attached to `j` precisely when `j` is reflexively reachable from `k`. The alternative
is a mixture of the uniform null and `Beta(1, β k)`; all expressions are density evaluations,
not probabilities of singleton observations. The local effect/null likelihood ratio exceeds
one exactly when the alternative density does.

Independent Laplace priors on raw binary edges give the stated log posterior wherever the
likelihood is positive, with a graph-independent normalizing constant. The regularization
parameter is nonnegative. The source's choice of this parameter by minimizing AIC is
methodological context; no AIC-fitting or selection assumptions are imposed here.

Attachment priors depending only on positive-length transitive closure give equal likelihood
for equal closures and allow a likelihood maximum among closed representatives. Uniform
attachments are an instance. The analogous posterior restriction holds when the graph prior is
closure-invariant as well. In the chain counterexample, a graph-dependent attachment prior gives
different likelihoods within one closure class, and for `lam > 2 * log r` the Laplace edge prior
centred on the chain makes the chain, which is not transitively closed, a maximum a posteriori
network.

The observation domain includes both endpoints of `[0,1]`. Mathlib's Beta density uses zero
at those endpoints, a valid density representative. Positivity is therefore required only
for the real-log identity, rather than silently assuming it at every admissible observation.

Source: H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka, T. Beißbarth,
"Large scale statistical inference of signaling pathways from RNAi and microarray data",
BMC Bioinformatics 8 (2007), 386, sections "Generalized Inference Framework" and
"Regularization", https://doi.org/10.1186/1471-2105-8-386. -/
public theorem_wanted marginalLikelihood_regularization_closure
    (n m : ℕ) (hn : 0 < n) (D : Fin m → Fin n → ℝ)
    (hD : ∀ i k, D i k ∈ Set.Icc (0 : ℝ) 1)
    (π β : Fin n → ℝ) (hπ : ∀ k, π k ∈ Set.Icc (0 : ℝ) 1)
    (hβ : ∀ k, 0 < β k) (w : AttachmentPrior n m)
    (hw : ∀ Φ i j, 0 ≤ w Φ i j) (hw_sum : ∀ Φ i, ∑ j, w Φ i j = 1)
    (belief : Fin n → Fin n → ℝ)
    (hbelief : ∀ a b, belief a b ∈ Set.Icc (0 : ℝ) 1)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    (∀ (Φ : Network n) (θ : Attachments n m) (i : Fin m) (k : Fin n),
      (Predicts Φ k (θ i) → observationDensity Φ π β k (θ i) (D i k) =
        effectDensity (π k) (β k) (D i k)) ∧
      (¬ Predicts Φ k (θ i) → observationDensity Φ π β k (θ i) (D i k) = 1)) ∧
    (∀ Φ : Network n, marginalDensity D π β w Φ = likelihood D π β w Φ) ∧
    (∀ i k, effectDensity (π k) (β k) (D i k) / 1 > 1 ↔
      effectDensity (π k) (β k) (D i k) > 1) ∧
    (∀ Φ : Network n, graphPrior lam belief Φ = Real.exp (-lam * edgePenalty Φ belief)) ∧
    (∀ Φ : Network n, 0 < likelihood D π β w Φ →
      0 < evidence D π β w lam belief ∧
      Real.log (posterior D π β w lam belief Φ) =
        Real.log (likelihood D π β w Φ) - lam * edgePenalty Φ belief -
          Real.log (evidence D π β w lam belief)) ∧
    (∀ Φ : Network n, closure (closure Φ) = closure Φ) ∧
    (ClosureInvariant w →
      (∀ Φ Ψ, closure Φ = closure Ψ →
        likelihood D π β w Φ = likelihood D π β w Ψ) ∧
      (∀ Φ, likelihood D π β w (closure Φ) = likelihood D π β w Φ) ∧
      ∃ Φ, closure Φ = Φ ∧ ∀ Ψ, likelihood D π β w Ψ ≤ likelihood D π β w Φ) ∧
    (ClosureInvariant (fun (_ : Network n) (_ : Fin m) (_ : Fin n) => 1 / (n : ℝ)) ∧
      ∀ (_ : Network n) (_ : Fin m), ∑ _j : Fin n, (1 / (n : ℝ)) = 1) ∧
    (∀ prior : Network n → ℝ,
      (∀ Φ, 0 ≤ prior Φ) →
      (∃ Φ, 0 < marginalDensity D π β w Φ * prior Φ) →
      (ClosureInvariant w ∧ ∀ Φ Ψ, closure Φ = closure Ψ → prior Φ = prior Ψ) →
      (∀ Φ Ψ, closure Φ = closure Ψ →
        posteriorWithPrior D π β w prior Φ = posteriorWithPrior D π β w prior Ψ) ∧
      ∃ Φ, closure Φ = Φ ∧
        ∀ Ψ, posteriorWithPrior D π β w prior Ψ ≤ posteriorWithPrior D π β w prior Φ) ∧
    RawGraphCounterexample

end WantedExt.Biology.NestedEffectsLikelihoodWanted
