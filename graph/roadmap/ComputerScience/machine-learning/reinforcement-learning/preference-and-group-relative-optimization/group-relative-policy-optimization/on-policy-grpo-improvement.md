# On-policy GRPO reward improvement

Let $\rho$ be a probability measure on a measurable prompt space $X$. At step $k\ge 0$,
use the current response distribution $\pi_{k,x}$ on a measurable space $Y$ for sampling at each prompt $x$.
Suppose the candidate distribution satisfies $\pi_x\ll\pi_{k,x}$ at each $x$.
Take $r:X\times Y\to[0,1]$ measurable in the response for each prompt and $0<\varepsilon\le 3/4$.

Let $J_x$ denote expected reward and $L_x(\pi;\pi_k)$ the unclipped GRPO objective with
population normalizer $s_x=\sqrt{\operatorname{Var}_{\pi_{k,x}}(r(x,\cdot))+\varepsilon}$.
With $\mathrm{TV}$ the supremum of absolute probability differences over measurable events,
for $\rho$-almost every $x$ one has

$$
J_x(\pi)-J_x(\pi_k)\ge L_x(\pi;\pi_k)
 -2\frac{1-s_x}{s_x}\,\mathrm{TV}(\pi_x,\pi_{k,x}).
$$

## Depends on

- [Unclipped GRPO objective](unclipped-grpo-objective.md)
- [σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Group-relative advantage](group-relative-advantage.md)
- [Absolute continuity and the Radon–Nikodym density](../../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/absolute-continuity-and-the-radon-nikodym-density.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Total variation distance between finite measures](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [GRPO reward improvement per prompt](grpo-improvement-per-prompt.md)
- [Total variation distance from a measure to itself](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist-self.md)

## Sources

- Y. Mroueh, N. Dupuis, B. Belgodere, A. Nitsure, M. Rigotti, K. Greenewald, J. Navratil, J. Ross and J. Rios, [*Revisiting Group Relative Policy Optimization: Insights into On-Policy and Off-Policy Training*](https://proceedings.iclr.cc/paper_files/paper/2026/file/b4008025c2182bfe16fcc8566ee14d64-Paper-Conference.pdf), ICLR 2026, §3.1, Corollary 1 and the specialization preceding it, p. 4.
