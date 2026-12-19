# Unclipped GRPO objective

Let $X$ be a set of prompts and $Y$ a measurable space of responses. A policy $q$ assigns a
probability measure $q_x$ on $Y$ to each $x\in X$. For a reward $r:X\times Y\to[0,1]$ with
$r(x,\cdot)$ measurable for each $x$, write $J_x(q)=\int_Y r(x,y)\,dq_x(y)$.

Let $\alpha$ be the sampling policy and $\pi$ a candidate policy with $\pi_x\ll\alpha_x$ for
every $x$. Use a nonnegative real-valued version $w_x=d\pi_x/d\alpha_x$ of the Radon–Nikodym
density, defined up to $\alpha_x$-null sets. For $0<\varepsilon<1$, use the population group-relative advantage
$A_\alpha(x,y)=(r(x,y)-J_x(\alpha))/s_x$, where
$s_x=\sqrt{\operatorname{Var}_{\alpha_x}(r(x,\cdot))+\varepsilon}$.

The **unclipped GRPO objective** at prompt $x$ is

$$
L_x(\pi;\alpha)=\int_Y w_x(y) A_\alpha(x,y)\,d\alpha_x(y).
$$

## Depends on

- [σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Group-relative advantage](group-relative-advantage.md)
- [Absolute continuity and the Radon–Nikodym density](../../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/absolute-continuity-and-the-radon-nikodym-density.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

None.

## Sources

- Y. Mroueh, N. Dupuis, B. Belgodere, A. Nitsure, M. Rigotti, K. Greenewald, J. Navratil, J. Ross and J. Rios, [*Revisiting Group Relative Policy Optimization: Insights into On-Policy and Off-Policy Training*](https://proceedings.iclr.cc/paper_files/paper/2026/file/b4008025c2182bfe16fcc8566ee14d64-Paper-Conference.pdf), ICLR 2026, §3, equations (1)–(3), p. 3, in the bounded reward setting of Theorem 1. The density notation makes the importance ratio in (3) precise.
