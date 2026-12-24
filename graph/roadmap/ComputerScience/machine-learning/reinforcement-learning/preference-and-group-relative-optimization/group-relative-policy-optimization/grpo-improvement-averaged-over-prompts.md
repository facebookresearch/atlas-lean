# GRPO reward improvement averaged over prompts

Let $x$ have law $\rho$ on a measurable prompt space $X$. Fix a step $k\ge 0$. For each $x$, the candidate,
current and sampling policies give probability measures $\pi_x$, $\pi_{k,x}$ and $\alpha_x$
on a measurable response space $Y$, with $\pi_x\ll\alpha_x$.
Fix $0<\varepsilon\le 3/4$ and a reward $r:X\times Y\to[0,1]$ measurable in the response
for each prompt. Let $J_x$ denote expected reward and $L_x(\pi;\alpha)$ the unclipped GRPO
objective with population normalizer $s_x=\sqrt{\operatorname{Var}_{\alpha_x}(r(x,\cdot))+\varepsilon}$.

Using the supremum of absolute probability differences over measurable events for $\mathrm{TV}$, set

$$
D_x=\mathrm{TV}(\pi_x,\alpha_x),\qquad C_x=\mathrm{TV}(\pi_{k,x},\alpha_x).
$$

Assume $J_x(\pi)$, $J_x(\pi_k)$, $L_x(\pi;\alpha)$, $s_x$, $D_x$ and $C_x$ are measurable
as functions of $x$. Write $\mathbb E$ for expectation under $\rho$ and put

$$
M=\left(\mathbb E\left[\left(\frac{1-s_x}{s_x}\right)^2\right]\right)^{1/2}.
$$

Then

$$
\mathbb E[J_x(\pi)]-\mathbb E[J_x(\pi_k)]
\ge \mathbb E[L_x(\pi;\alpha)]-2M\left(\mathbb E[D_x^2]\right)^{1/2}-2\mathbb E[C_x].
$$

## Depends on

- [Unclipped GRPO objective](unclipped-grpo-objective.md)
- [σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Group-relative advantage](group-relative-advantage.md)
- [Absolute continuity and the Radon–Nikodym density](../../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/absolute-continuity-and-the-radon-nikodym-density.md)
- [Total variation distance between finite measures](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [GRPO reward improvement per prompt](grpo-improvement-per-prompt.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Popoviciu's inequality for bounded random variables](../../../../../Analysis/inequalities/kantorovich-bhatia-davis-and-popoviciu-inequalit/popoviciu-inequality-for-random-variables.md)
- [Total variation distance is nonnegative](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist-nonneg.md)
- [Total variation distance between probability measures is at most one](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist-le-one.md)
- [Gap between the GRPO objective and the reward gain](grpo-objective-gap.md)

## Sources

- Y. Mroueh, N. Dupuis, B. Belgodere, A. Nitsure, M. Rigotti, K. Greenewald, J. Navratil, J. Ross and J. Rios, [*Revisiting Group Relative Policy Optimization: Insights into On-Policy and Off-Policy Training*](https://proceedings.iclr.cc/paper_files/paper/2026/file/b4008025c2182bfe16fcc8566ee14d64-Paper-Conference.pdf), ICLR 2026, §3.1, definition of $M_{\alpha,r,\varepsilon}$ and equation (4), p. 4; Appendix C.1, final two inequalities, p. 16. The measurability assumptions specify the prompt averages in (4).
