# Gap between the GRPO objective and the reward gain

Fix a step $k\ge 0$ and a prompt $x$. Let $\pi_x$, $\alpha_x$ and $\pi_{k,x}$ be the candidate, sampling and
current response distributions on a measurable space $Y$, with $\pi_x\ll\alpha_x$.
For a measurable reward $r(x,\cdot):Y\to[0,1]$ and $0<\varepsilon\le 3/4$, let $J_x$ denote
expected reward, $L_x$ the unclipped GRPO objective and $s_x$ the population normalizer
$\sqrt{\operatorname{Var}_{\alpha_x}(r(x,\cdot))+\varepsilon}$. Then

$$
L_x(\pi;\alpha)-\bigl(J_x(\pi)-J_x(\pi_k)\bigr)
=\frac{1-s_x}{s_x}\bigl(J_x(\pi)-J_x(\alpha)\bigr)
 + J_x(\pi_k)-J_x(\alpha).
$$

## Depends on

- [Unclipped GRPO objective](unclipped-grpo-objective.md)
- [σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Group-relative advantage](group-relative-advantage.md)
- [Absolute continuity and the Radon–Nikodym density](../../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/absolute-continuity-and-the-radon-nikodym-density.md)

## Proof depends on

- [Lebesgue decomposition theorem](../../../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)
- [Change of measure for importance weights](../../../bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/integral-weight-mul.md)

## Sources

- Y. Mroueh, N. Dupuis, B. Belgodere, A. Nitsure, M. Rigotti, K. Greenewald, J. Navratil, J. Ross and J. Rios, [*Revisiting Group Relative Policy Optimization: Insights into On-Policy and Off-Policy Training*](https://proceedings.iclr.cc/paper_files/paper/2026/file/b4008025c2182bfe16fcc8566ee14d64-Paper-Conference.pdf), ICLR 2026, Appendix C.1, p. 15, final identity, with the range of $\varepsilon$ in §3.1, p. 4.
