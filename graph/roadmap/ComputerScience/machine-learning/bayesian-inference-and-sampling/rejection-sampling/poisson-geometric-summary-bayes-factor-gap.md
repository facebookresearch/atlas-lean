# Poisson versus geometric: the Bayes factor based on the sum

Let $n\ge1$, let $x=(x_1,\ldots,x_n)\in\mathbb N_0^n$ be observed, and let $s=\sum_ix_i$. Compare two models for $x$:

- model 1: $x_1,\ldots,x_n$ independent Poisson$(\lambda)$, $P(x_i=k)=e^{-\lambda}\lambda^k/k!$, with a prior probability measure $\pi_1$ on $\lambda\in(0,\infty)$;
- model 2: $x_1,\ldots,x_n$ independent geometric on $\{0,1,2,\ldots\}$, $P(x_i=k)=p(1-p)^k$, with a prior probability measure $\pi_2$ on $p\in(0,1)$.

Let $w_m(x)$ be the marginal likelihood of $x$ under model $m$, the probability of $x$ integrated against $\pi_m$, and $w_m^S(s)$ the marginal likelihood of $S=\sum_ix_i$ at $s$, both positive. Let $B_{12}(x)=w_1(x)/w_2(x)$ be the Bayes factor and $B_{12}^S(x)=w_1^S(s)/w_2^S(s)$ the Bayes factor based on $S$ alone.

1. $S$ is a [sufficient statistic](../../../../Probability/statistical-estimation/sufficient-statistics-and-the-factorization-theo/is-sufficient-pmf.md) in each model. Given $S=s$, whatever the parameter, the data are multinomial $(s;\tfrac1n,\ldots,\tfrac1n)$ under model 1, with conditional probability $s!/(\prod_ix_i!\,n^s)$ of $x$, and uniform on the $\binom{s+n-1}{n-1}$ vectors in $\mathbb N_0^n$ with sum $s$ under model 2.
2. For every choice of the priors $\pi_1$ and $\pi_2$,

    $$B_{12}(x)=B_{12}^S(x)\cdot\frac{s!}{\prod_ix_i!\;n^{s}}\binom{s+n-1}{n-1}.$$

## Depends on

- [Sufficient statistic for a discrete family](../../../../Probability/statistical-estimation/sufficient-statistics-and-the-factorization-theo/is-sufficient-pmf.md)

## Proof depends on

- [Stars and bars](../../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/card-sum-eq-choose.md)

## Remarks

For $n=2$ and $x=(2,0)$ the factor in item 2 is $\tfrac14\cdot3=\tfrac34$, so $B_{12}(x)\ne B_{12}^S(x)$: a statistic can be sufficient in each model and still give another Bayes factor. Rejection ABC that compares only the sums, at a tolerance below one, conditions on $S=s$ exactly, by [exactness at tolerance below one](abc-integer-summary-exact-below-the-gap.md) for the pair of model index and parameter. So the Bayes factor it targets is $B_{12}^S$, not $B_{12}$.

## Sources

- C. P. Robert, J.-M. Cornuet, J.-M. Marin and N. S. Pillai, "Lack of confidence in approximate Bayesian computation model choice", *Proceedings of the National Academy of Sciences of the USA* 108(37) (2011), 15112–15117, <https://doi.org/10.1073/pnas.1102900108>; read in the published text (open access) and in the authors' copy arXiv:1102.4432v4. The paper has no numbered sections. In the paragraph "Arbitrary Ratios", conditioning on the sum $S=\sum_iy_i$ gives different model-specific laws, multinomial $\mathcal M(S;1/n,\ldots,1/n)$ in the Poisson case and uniform over the $y$'s with $\sum_iy_i=S$ in the geometric case, with the ratio $g_1(y)/g_2(y)=\binom{n+S-1}{S}S!\,n^{-S}\big/\prod_iy_i!$. Its Eq. 1, in the paragraph "The Difficulty with ABC-MC", is $B_{12}(y)=\frac{g_1(y)}{g_2(y)}B_{12}^\eta(y)$ whenever $\eta$ is sufficient in each model.
