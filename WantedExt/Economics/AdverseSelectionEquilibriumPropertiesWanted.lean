/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.Isometry
public import WantedExt.Economics.PerfectCompetitionWithAdverseSelectionWanted
import all WantedExt.Economics.PerfectCompetitionWithAdverseSelectionWanted

/-!
# Properties of competitive equilibria with adverse selection

The wanted properties of the equilibria of perfect competition with adverse selection,
`WantedExt.Economics.PerfectCompetitionWithAdverseSelection.equilibrium`: an equilibrium is a
weak equilibrium, a contract with a positive price leaves some consumer indifferent, and the
price vector is continuous; with the bound on marginal rates of substitution extended to all
prices from zero to the largest cost, the price vector is Lipschitz and almost everywhere
differentiable. The statement refers to the wanted set of equilibria as `❰equilibrium❱`, through
`import all`.
-/

@[expose] public section

open MeasureTheory TopologicalSpace

namespace WantedExt.Economics.AdverseSelectionEquilibriumProperties

open WantedExt.Economics.PerfectCompetitionWithAdverseSelection

/-- **Properties of competitive equilibria with adverse selection.** Let $E = [\Theta, X, \mu]$
be an economy satisfying the assumptions of perfect competition with adverse selection. That is,
$\Theta$ and $X$ are compact separable metric spaces, with their Borel $\sigma$-algebras and the
product $\sigma$-algebra on $\Theta \times X$, and $d$ is the metric of $X$; $\mu$ is a nonzero
finite measure on $\Theta$; a consumer of type $\theta$ who buys contract $x$ at price $p$ gets
real-valued utility $U(x, p, \theta)$, strictly decreasing in $p$, and costs a firm
$c(x, \theta) \ge 0$; $U$ is continuous in $(x, p, \theta)$ and $c$ in $(x, \theta)$; and $L$ is
a constant such that for all $p \le p'$ in the image of $c$, all $x, x' \in X$ and all
$\theta \in \Theta$, if $U(x, p, \theta) \le U(x', p', \theta)$ then $p' - p \le L\, d(x, x')$.
Let $(p^\ast, \alpha^\ast)$ be an equilibrium of $E$, as perfect competition with adverse
selection defines it: a pair of a measurable price vector $p^\ast : X \to \mathbb{R}$ and an
allocation $\alpha^\ast$, a finite measure on $\Theta \times X$ whose marginal on $\Theta$ is $\mu$,
such that some sequence of perturbations converging to $E$ has weak equilibria converging to
$(p^\ast, \alpha^\ast)$. Then:

1. $(p^\ast, \alpha^\ast)$ is a weak equilibrium of $E$, with every contract available and
   utilities compared in the extended real numbers: $p^\ast$ is measurable, the marginal of
   $\alpha^\ast$ on $\Theta$ is $\mu$, and for $\alpha^\ast$-almost every $(\theta, x)$ the price
   $p^\ast(x)$ is the conditional expectation of the cost given the contract and
   $U(x, p^\ast(x), \theta) = \sup_{x' \in X} U(x', p^\ast(x'), \theta)$;
2. for every contract $x'$ with $p^\ast(x') > 0$ there is $(\theta, x)$ in the support of
   $\alpha^\ast$ with $U(x, p^\ast(x), \theta) = U(x', p^\ast(x'), \theta)$ and
   $c(x', \theta) \ge p^\ast(x')$;
3. $p^\ast$ is continuous;
4. if moreover, for all $p \le p'$ with $p \ge 0$ and $p' \le c(x_0, \theta_0)$ for some
   $(x_0, \theta_0) \in X \times \Theta$, all $x, x' \in X$ and all $\theta \in \Theta$,
   $U(x, p, \theta) \le U(x', p', \theta)$ implies $p' - p \le L\, d(x, x')$, then
   $|p^\ast(x) - p^\ast(x')| \le L\, d(x, x')$ for all $x, x' \in X$, and for every natural
   number $k$ and every isometric embedding $e$ of $X$ into $\mathbb{R}^k$ with the Euclidean
   distance, every function $f : \mathbb{R}^k \to \mathbb{R}$ with $f(e(x)) = p^\ast(x)$ for all
   $x \in X$ is differentiable within $e(X)$ at Lebesgue-almost every point of $e(X)$.

Source: [E. M. Azevedo and D. Gottlieb, *Perfect competition in markets with adverse
selection* (Section 4.1, Proposition 1, with its proof in the Appendix, Lemmas 3, 4 and
5)][azevedo2016perfect], the authors' accepted version of August 31, 2016, whose numbering this
follows; the article was published in *Econometrica* 85(1) (2017), 67–105. The source states the
Lipschitz bound and the almost everywhere differentiability under its bound on marginal rates of
substitution for prices in the image of $c$ only. Its proofs of continuity and of item 1 use the
Lipschitz bound of its Lemma 2 on the prices of perturbations, which needs the bound for all
prices from $0$ to the largest cost, and its proof of item 2 (Lemma 5) uses that every point of
the support of $\alpha^\ast$ is optimal, which rests on item 1 and on continuity; the source does
not prove continuity, item 1 or item 2 under the bound for prices in the image of $c$ only. -/
public theorem_wanted properties_of_mem_equilibrium (Θ X : Type*)
    [MetricSpace Θ] [CompactSpace Θ] [SeparableSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace X] [CompactSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : FiniteMeasure Θ) (hμ : (μ : Measure Θ) ≠ 0)
    (U : X → ℝ → Θ → ℝ) (c : X → Θ → ℝ)
    (hprice : ∀ (x : X) (θ : Θ), StrictAnti (fun p => U x p θ))
    (hcost : ∀ (x : X) (θ : Θ), 0 ≤ c x θ)
    (hU : Continuous (fun z : (X × ℝ) × Θ => U z.1.1 z.1.2 z.2))
    (hc : Continuous (fun z : X × Θ => c z.1 z.2))
    (L : ℝ)
    (hL : ∀ (p p' : ℝ), p ≤ p' →
      p ∈ Set.range (fun z : X × Θ => c z.1 z.2) →
      p' ∈ Set.range (fun z : X × Θ => c z.1 z.2) →
      ∀ (x x' : X) (θ : Θ), U x p θ ≤ U x' p' θ → p' - p ≤ L * dist x x') :
    ∀ (p : X → ℝ) (α : FiniteMeasure (Θ × X)),
      (p, α) ∈ (❰equilibrium❱ Θ X μ hμ U c hprice hcost hU hc L hL).1 →
      WeakEquilibrium Θ X μ (fun x q θ => (U x q θ : EReal)) c Set.univ p α ∧
        (∀ x' : X, 0 < p x' → ∃ (θ : Θ) (x : X), (θ, x) ∈ (α : Measure (Θ × X)).support ∧
          U x (p x) θ = U x' (p x') θ ∧ p x' ≤ c x' θ) ∧
        Continuous p ∧
        ((∀ (q q' : ℝ), 0 ≤ q → q ≤ q' → (∃ z : X × Θ, q' ≤ c z.1 z.2) →
            ∀ (x x' : X) (θ : Θ), U x q θ ≤ U x' q' θ → q' - q ≤ L * dist x x') →
          (∀ x x' : X, |p x - p x'| ≤ L * dist x x') ∧
          ∀ (k : ℕ) (e : X → EuclideanSpace ℝ (Fin k)), Isometry e →
            ∀ f : EuclideanSpace ℝ (Fin k) → ℝ, (∀ x, f (e x) = p x) →
              ∀ᵐ y ∂volume, y ∈ Set.range e → DifferentiableWithinAt ℝ f (Set.range e) y)

end WantedExt.Economics.AdverseSelectionEquilibriumProperties
