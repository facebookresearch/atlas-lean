# Metropolis–Hastings acceptance probability for densities

Let $E$ be a measurable space with a σ-finite measure $\lambda$.
Take a measurable $p:E\to[0,\infty)$ and a jointly measurable
$q:E\times E\to[0,\infty)$, using the product σ-algebra, with

$$
0<Z=\int_E p\,d\lambda<\infty,\qquad
\int_E q(x,y)\,\lambda(dy)=1\quad(x\in E).
$$

The target is $\pi(dx)=Z^{-1}p(x)\lambda(dx)$ and the proposal from $x$
is $Q(x,dy)=q(x,y)\lambda(dy)$. Write $a(x,y)=p(x)q(x,y)$.
The **Metropolis–Hastings acceptance probability** for a proposal $y$ from $x$ is

$$
\alpha(x,y)=
\begin{cases}
\min\{1,a(y,x)/a(x,y)\},& a(x,y)>0,\\
1,& a(x,y)=0.
\end{cases}
$$

## Depends on

- [σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [σ-finite measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Product σ-algebra from coordinate projections](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md)
- [Lower Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Sources

- G. O. Roberts and J. S. Rosenthal, *General state space Markov chains and MCMC algorithms*, Probability Surveys 1 (2004), 20–71, [doi:10.1214/154957804100000024](https://doi.org/10.1214/154957804100000024), [arXiv:math/0404033v4](https://arxiv.org/abs/math/0404033v4), §1.1, (1), p. 21, and §2.1, pp. 23–24 (acceptance rule and proposal density in the proof of Proposition 2).
- C. Andrieu and G. O. Roberts, *The pseudo-marginal approach for efficient Monte Carlo computations*, Annals of Statistics 37 (2009), 697–725, [doi:10.1214/07-AOS574](https://doi.org/10.1214/07-AOS574), [electronic reprint, arXiv:0903.5480v1](https://arxiv.org/abs/0903.5480v1), §1, pp. 1–3 (σ-finite reference measure and the marginal column of Table 1).
