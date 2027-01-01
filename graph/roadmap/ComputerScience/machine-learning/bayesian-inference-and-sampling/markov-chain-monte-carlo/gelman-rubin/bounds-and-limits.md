# Bounds, limits and failure cases for potential scale reduction

Consider the basic factor $\widehat R_{\mathrm{basic}}$ and Gelman and Rubin’s corrected factor $\sqrt{\widehat R}$ for $m\ge 2$ chains with $n\ge 2$ retained real observations each. The questions concern the smallest possible basic factor, its behaviour under stationarity, and whether a value near one can distinguish sampling from the target from sampling near just one mode.

For the limits, each chain is a real sequence whose law on the product Borel space is invariant under the one-sided left shift and gives every shift-invariant measurable set probability zero or one. The chain means $\bar x_{i\cdot}$, chain variances $s_i^2$ and mean squares $W,B$ use the first $n$ observations. Write $D$ for the estimated variance of the corrected squared scale and $\mathrm{df}$ for the resulting degrees of freedom when $D>0$.

## Depends on

- [Gelman–Rubin variance estimate](variance-estimate.md)
- [Basic potential scale reduction factor](basic-factor.md)
- [Gelman–Rubin corrected potential scale reduction factor](corrected-factor.md)
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Product σ-algebra of a family of measurable spaces](../../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)
- [The one-sided left shift](../../../../../Dynamics/ergodic-theory/mixing/shift.md)
- [Invariant set of a map](../../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/is-invariant-set.md)
- [Markov kernel of a transition rule](../pmf-kernel.md)
- [Stationary distribution](../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)

## Proof depends on

- [Corrected scale reduction in terms of the between-to-within ratio](variance-ratio-form.md)
- [Birkhoff averages along the Bernoulli shift are empirical means](../../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-average-shift-eval-zero.md)
- [Birkhoff pointwise ergodic theorem (ergodic case)](../../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)
- [Strong law of large numbers from the ergodic theorem](../../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md)
- [Convergence in measure in the textbook ε-formulation](../../../../../Probability/convergence-of-measures/convergence-in-probability/tendsto-in-measure-iff-tendsto-measure-a.md)
- [Continuous mapping for convergence in probability to a constant](../../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/comp-const-of-continuous-at.md)

## Expansion

- Establish the bound $\widehat R_{\mathrm{basic}}\ge\sqrt{(n-1)/n}$ for $W>0$, including equality for identical nonconstant chains with $B=0$.
- For fixed $m$ and strictly stationary ergodic chains sharing a marginal law of mean $\mu$ and variance $0<\sigma^2<\infty$, use the ergodic theorem for the first two moments to establish $\bar x_{i\cdot}\to\mu$, $s_i^2\to\sigma^2$, $W\to\sigma^2$ and $B/n\to0$, then use continuity of the square root to prove convergence of the basic factor to one in probability, accounting for the event $W=0$.
- Construct a finite two-mode target and a transition rule preserving it but trapping every chain in the same component, with the basic factor tending to one while the chain laws fail to approach the target.
- Determine when the corrected factor also tends to one under the stationarity hypotheses, including conditions for $D>0$, $\mathrm{df}>2$ and divergence of $\mathrm{df}$ as $n$ grows.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`Ergodic.of_preimage_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/Ergodic/Ergodic.lean#L84-L87) and [`PreErgodic.prob_eq_zero_or_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/Ergodic/Ergodic.lean#L124-L126) for the invariant-set formulation of ergodicity.
- A. Gelman and D. B. Rubin, [*Inference from Iterative Simulation Using Multiple Sequences*](https://sites.stat.columbia.edu/gelman/research/published/itsim.pdf), Statistical Science 7 (1992), 457–472 (published article, Gelman’s Columbia copy), §2.2, pp. 460–461, (3)–(4) and steps 5–6 for the estimates and limiting discussion; §1.2, p. 458 and §2.4, p. 461 for disjoint regions and chains near different modes; §3.7, p. 465, (20) for the correction.
- D. Vats and C. Knudson, [*Revisiting the Gelman-Rubin Diagnostic*](https://arxiv.org/pdf/1812.09384v3), arXiv:1812.09384v3 (2020), §3.1, p. 7, (4) and the discussion below it for the basic factor and its limiting motivation. Journal edition: [Statistical Science 36 (2021), 518–529](https://doi.org/10.1214/20-STS812) (not read; unverified).
