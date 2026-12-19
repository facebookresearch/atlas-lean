# Girsanov KL error bound for continuous reverse-time diffusion

Let $d\ge 1$ be an integer and $0<T<\infty$. Suppose a probability law $q$
on $\mathbb R^d$ and a measurable score estimate $s:[0,T]\times\mathbb R^d\to\mathbb R^d$
satisfy the regularity conditions for the reverse Ornstein–Uhlenbeck KL bound.
Write $q_t$ for the forward marginal from $q$ at time $t$, $r_t=\nabla\log q_t$
for its density score and $s_t=s(t,\cdot)$. Define the mean squared score error
per unit time by

$$
\varepsilon^2=\frac1T\int_0^T\int_{\mathbb R^d}
\|s_t(y)-r_t(y)\|^2\,q_t(dy)\,dt.
$$

Let $Q$ and $P$ be the exact and approximate reverse Ornstein–Uhlenbeck path
laws, started respectively from $q_T$ and $\gamma=\mathcal N(0,I_d)$. Write
$Q_x,P_x$ for their conditional path laws given the starting point $x$, and
$p_T$ for the terminal law under $P$. Then the terminal law under $Q$ is $q$,
and the Kullback–Leibler divergence $D$ satisfies

$$
\begin{aligned}
D(q\,\|\,p_T) &\le D(Q\,\|\,P)\\
&= D(q_T\,\|\,\gamma)+\int_{\mathbb R^d}D(Q_x\,\|\,P_x)\,q_T(dx)\\
&= D(q_T\,\|\,\gamma)+T\varepsilon^2.
\end{aligned}
$$

Here $D(\mu\,\|\,\nu)$ uses natural logarithms and takes the value $+\infty$
if $\mu$ is not absolutely continuous with respect to $\nu$ or the log density
ratio is not $\mu$-integrable.

## Depends on

- [Regularity conditions for the reverse Ornstein–Uhlenbeck KL bound](reverse-ou-kl-regularity.md)
- [Exact and approximate reverse Ornstein–Uhlenbeck path laws](reverse-ou-path-laws.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [Standard Gaussian measure via its density](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)
- [Regular conditional distribution (kernel form)](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

- [Anderson's reverse-time stochastic differential equation](../flow-matching-and-probability-flow-ode/anderson-reverse-time-sde.md)
- [Existence of regular conditional distributions (kernel form)](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md)
- [Data-processing inequality for the Kullback–Leibler divergence](../../../../InformationTheory/information-inequalities/data-processing-inequality/kl-div-map-le.md)
- [Chain rule for the relative entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div-comp-prod-eq-add.md)
- [Girsanov–Meyer theorem for continuous local martingales](../../../../Probability/stochastic-calculus/stochastic-differential-equations/continuous-semimartingales-bdg-and-girsanov/girsanov-theorem-for-continuous-local-martingales.md)
- [Novikov and Kazamaki criteria for uniform integrability of stochastic exponentials](../../../../Probability/stochastic-calculus/stochastic-differential-equations/continuous-semimartingales-bdg-and-girsanov/novikov-and-kazamaki-martingale-criteria.md)
- [Martingale property for progressive integrands](../../../../Probability/stochastic-calculus/it-integral/martingale-ito-integral-of-is-progressiv.md)
- [Lower semicontinuity of the Kullback–Leibler divergence on a Polish space](../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/lower-semicontinuity-under-weak-convergence/lower-semicontinuity-on-a-polish-space.md)

## Expansion

The statement follows Song, Durkan, Murray and Ermon, Appendix A, where the
conditional term is used only after averaging over the starting point, as in
their (15). A sound expansion adds pages for the proof steps that no page
states yet and links them under `## Proof depends on`:

- strong existence and pathwise uniqueness from each fixed starting point for
  SDEs on $\mathbb R^d$ with time-dependent drift, Lipschitz in space uniformly
  in time with at most linear growth, and constant nondegenerate noise;
- identification of the regular conditional distributions $Q_x$ and $P_x$ with
  a measurable family of laws of the solutions started at $x$;
- the conditional term of the chain rule as the integral
  $\int D(Q_x\,\|\,P_x)\,q_T(dx)$ of kernel divergences.

The fixed-start identity $D(Q_x\,\|\,P_x)=\mathbb E_{Q_x}\int_0^T\|s_{T-u}(Y_u)-r_{T-u}(Y_u)\|^2\,du$
is not stated here: the localized entropy formula behind it was read only in
an unrefereed version.

## Sources

- Y. Song, C. Durkan, I. Murray and S. Ermon, *Maximum Likelihood Training of Score-Based Diffusion Models*, NeurIPS 2021, [§2.2, equations (2)–(3), §4.1, Table 1 and Theorem 1, equation (8)](https://proceedings.neurips.cc/paper_files/paper/2021/file/0a9fdbb17feb6ccb7ec405cfb85222c4-Paper.pdf); [Appendix A, pp. 15–16, assumptions (i)–(xii) and equations (14)–(18)](https://proceedings.neurips.cc/paper_files/paper/2021/file/0a9fdbb17feb6ccb7ec405cfb85222c4-Supplemental.pdf) for the path comparison. This is the variance-preserving case $\beta(t)=2$ with prior $\gamma$. The score integral is for the **average** conditional divergence in (15), not for each fixed starting point.
- D. Lacker, *Hierarchies, entropy, and quantitative propagation of chaos for mean field diffusions*, [author version, arXiv:2105.02983v2](https://arxiv.org/pdf/2105.02983v2), Definition 2.1, Lemma 4.4, Remark 4.5 and Appendix A, for localization of the drift change with constant invertible noise. Journal edition: *Probability and Mathematical Physics* 4 (2023), 377–432 (not read; unverified).
- Original reference: S. Chen, S. Chewi, J. Li, Y. Li, A. Salim and A. R. Zhang, [*Sampling is as easy as learning the score: theory for diffusion models with minimal data assumptions*](https://openreview.net/forum?id=zyLVMgsZ0U_), ICLR 2023, §5.2 and Theorem 2 (not read; unverified).
