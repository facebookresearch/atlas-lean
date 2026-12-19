# Exact and approximate reverse Ornstein–Uhlenbeck path laws

Let $d\ge 1$ be an integer and $0<T<\infty$. Suppose a data law $q$ on
$\mathbb R^d$ and a measurable score estimate $s:[0,T]\times\mathbb R^d\to\mathbb R^d$
satisfy the regularity conditions for the reverse Ornstein–Uhlenbeck KL bound.
Let $q_t$ be the forward Ornstein–Uhlenbeck marginal from $q$ at time $t$,
$r_t=\nabla\log q_t$ its density score and $s_t=s(t,\cdot)$.
Set $\gamma=\mathcal N(0,I_d)$, the standard Gaussian law.

Use elapsed reverse time $u\in[0,T]$. On the space $C([0,T],\mathbb R^d)$
with its Borel sets for the uniform norm, define $Q$ and $P$ as the respective
laws of the solutions $Y$ and $Z$ of

$$
\begin{aligned}
dY_u &= \bigl(Y_u+2r_{T-u}(Y_u)\bigr)\,du+\sqrt{2}\,dW_u,
& Y_0 &\sim q_T,\\
dZ_u &= \bigl(Z_u+2s_{T-u}(Z_u)\bigr)\,du+\sqrt{2}\,d\widehat W_u,
& Z_0 &\sim \gamma.
\end{aligned}
$$

In each equation the driving noise is a standard $d$-dimensional Brownian
motion independent of the initial value. No coupling of the two equations is
specified. Write $p_T$ for the law of $Z_T$. Write $Q_x$ and $P_x$ for
regular conditional distributions of the respective paths given their value $x$
at $u=0$: kernels from $\mathbb R^d$ to path space, unique up to $q_T$-null and
$\gamma$-null sets of starting points respectively. No identification with the
laws of the equations started at a fixed $x$ is made here.

## Depends on

- [Regularity conditions for the reverse Ornstein–Uhlenbeck KL bound](reverse-ou-kl-regularity.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [$d$-dimensional Brownian motion](../../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md)
- [Standard Gaussian measure via its density](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)
- [Regular conditional distribution (kernel form)](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Sources

- Y. Song, C. Durkan, I. Murray and S. Ermon, *Maximum Likelihood Training of Score-Based Diffusion Models*, NeurIPS 2021, [§§2–3, equations (1), (2) and (5), and Table 1](https://proceedings.neurips.cc/paper_files/paper/2021/file/0a9fdbb17feb6ccb7ec405cfb85222c4-Paper.pdf); [Appendix A, pp. 15–16, equations (14)–(17)](https://proceedings.neurips.cc/paper_files/paper/2021/file/0a9fdbb17feb6ccb7ec405cfb85222c4-Supplemental.pdf) for the path laws and conditioning. The variance-preserving case here takes $\beta(t)=2$, prior $\gamma$ and $u=T-t$ in the paper's time coordinate $t$.
