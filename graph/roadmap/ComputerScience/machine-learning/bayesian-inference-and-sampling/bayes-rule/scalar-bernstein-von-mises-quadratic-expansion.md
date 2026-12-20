# Scalar Bernstein–von Mises theorem with a quadratic expansion

Let $\pi$ be a probability density on $\mathbb R$ with respect to Lebesgue
measure, continuous and strictly positive at $t_0\in\mathbb R$. For positive
integers $n$, let $f_n:\mathbb R\to\mathbb R$ be measurable. Suppose that
$t_n\to t_0$ and $H_n\to H>0$ are real sequences with the following properties:

- For some $r,C>0$, for every sufficiently large $n$ and every $|u|<r$,

    $$
    \left|f_n(t_n+u)-f_n(t_n)-\tfrac12 H_n u^2\right|\le C|u|^3.
    $$

- For every $\varepsilon>0$,

    $$
    \liminf_{n\to\infty}\ \inf_{|t-t_n|\ge\varepsilon}
    \bigl(f_n(t)-f_n(t_n)\bigr)>0.
    $$

Then for all sufficiently large $n$ the integral
$Z_n=\int_{\mathbb R} e^{-nf_n(t)}\pi(t)\,dt$ is finite and positive.
For those $n$, let $T_n$ have density $t\mapsto e^{-nf_n(t)}\pi(t)/Z_n$.
The law of the centered and scaled parameter converges in total variation
to a normal law of mean zero and variance $1/H$:

$$
\lim_{n\to\infty}d_{\mathrm{TV}}\!\left(
  \mathcal L\bigl(\sqrt n\,(T_n-t_n)\bigr),\mathcal N(0,1/H)\right)=0.
$$

## Depends on

- [Gaussian distribution on the real line](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Total variation distance](../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Gaussian integral](../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)
- [Dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Scheffé's lemma](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/scheff-s-lemma/scheffe-lemma.md)

## Sources

- J. W. Miller, [*Asymptotic Normality, Concentration, and Coverage of Generalized Posteriors*](https://www.jmlr.org/papers/volume22/20-469/20-469.pdf), *Journal of Machine Learning Research* 22(168), 2021, §3, Theorem 4, pp. 5–6, assumptions (1)–(2) and conclusion (3.4) in dimension one; Appendix B, pp. 34–35, equation (B.2) and part (d) for the normalizing integral.
