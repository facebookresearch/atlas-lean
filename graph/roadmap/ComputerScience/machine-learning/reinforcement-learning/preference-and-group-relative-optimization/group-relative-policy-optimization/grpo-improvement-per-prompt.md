# GRPO reward improvement per prompt

Let $\rho$ be a probability measure on a measurable prompt space $X$. Fix a step $k\ge 0$.
For each prompt $x$, let $\pi_x$, $\pi_{k,x}$ and $\alpha_x$ be the candidate, current and sampling probability
measures on a measurable response space $Y$. Assume $\pi_x\ll\alpha_x$ for each $x$.
Let $r:X\times Y\to[0,1]$ be measurable in the response for each prompt, and fix
$0<\varepsilon\le 3/4$.

Write $J_x(q)$ for expected reward under $q_x$, $L_x(\pi;\alpha)$ for the unclipped GRPO
objective and $s_x=\sqrt{\operatorname{Var}_{\alpha_x}(r(x,\cdot))+\varepsilon}$ for its
population normalizer. Use $\mathrm{TV}(P,Q)=\sup_B |P(B)-Q(B)|$ over measurable events $B$.
Then for $\rho$-almost every $x$,

$$
J_x(\pi)-J_x(\pi_k)\ge L_x(\pi;\alpha)
-2\frac{1-s_x}{s_x}\,\mathrm{TV}(\pi_x,\alpha_x)
-2\,\mathrm{TV}(\pi_{k,x},\alpha_x).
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

- [Gap between the GRPO objective and the reward gain](grpo-objective-gap.md)
- [Popoviciu's inequality for bounded random variables](../../../../../Analysis/inequalities/kantorovich-bhatia-davis-and-popoviciu-inequalit/popoviciu-inequality-for-random-variables.md)
- [Expectations of bounded test functions differ by at most twice the total variation](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/integral-sub-integral-le-two-mul-total-v.md)
- [Total variation norm is twice the supremum over events](../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/tv-dist-eq-two-mul-total-variation-dist.md)

## Sources

- Y. Mroueh, N. Dupuis, B. Belgodere, A. Nitsure, M. Rigotti, K. Greenewald, J. Navratil, J. Ross and J. Rios, [*Revisiting Group Relative Policy Optimization: Insights into On-Policy and Off-Policy Training*](https://proceedings.iclr.cc/paper_files/paper/2026/file/b4008025c2182bfe16fcc8566ee14d64-Paper-Conference.pdf), ICLR 2026, §3.1, Theorem 1, pp. 3–4, including the condition on $\varepsilon$ immediately after the bound; Appendix C.1, pp. 15–16, including Lemma 1, equation (8), for the total variation estimate.
