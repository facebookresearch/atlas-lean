# Covariance induced by population stratification

Let $K$ be a finite population label with probabilities $w_k$, and let
$G\in\{0,1,2\}$ and $Y$ be genotype count and phenotype. Assume
$\mathbb E|Y|<\infty$, $\mathbb E[G\mid K=k]=2p_k$,
$\mathbb E[Y\mid K=k]=\mu_k$ and
$\operatorname{Cov}(G,Y\mid K=k)=0$ for positive-weight labels.
Write $\bar p=\sum_kw_kp_k$ and $\bar\mu=\sum_kw_k\mu_k$. Then

$$\operatorname{Cov}(G,Y)=
\sum_kw_k(2p_k-2\bar p)(\mu_k-\bar\mu).$$

Within-group independence is sufficient but stronger than the zero
conditional covariance used here. For one group the result is zero.
For two groups with weight $w$ on the first, it is
$2w(1-w)(p_1-p_2)(\mu_1-\mu_2)$.
For instance $w=1/2$, $p_1=1/4$, $p_2=3/4$,
$\mu_1=0$, $\mu_2=1$ give covariance $1/4$.

## Depends on

- [Normalizing a measure on an event](../../../../Probability/foundations/conditional-expectation-and-conditioning/the-measure-conditioned-on-an-event/normalizing-a-measure-on-an-event.md)
- [Covariance as an integral of centred real variables](../../../../Probability/moments/variances-and-covariances/covariance-as-a-centred-product-integral/covariance-as-an-integral-of-centred-real-variab.md)

## Proof depends on

- [Law of total expectation](../../../../Probability/moments/law-of-total-expectation-for-a-finite-partition/integral-eq-sum-measure-real-mul-integra.md)
- [The integral of a product of independent functions](../../../../Probability/foundations/independence-and-zero-one-laws/the-integral-of-a-product-of-independent-functio/the-integral-of-a-product-of-independent-functio.md)

## Background

- [Phenotype with population stratification](pheno-strat.md)
- [Lln ae and L1](../../../../Probability/laws-of-large-numbers/classical-inequalities-and-limit-theorems/lln-ae-and-l1.md)

## Expansion

- Almost-sure convergence of the sample covariance of i.i.d. pairs $(G,Y)$
  to $\operatorname{Cov}(G,Y)$.
- Limiting power one for the test that rejects when the absolute sample
  covariance of i.i.d. pairs $(G,Y)$ exceeds a threshold tending to zero
  in probability, provided $\operatorname{Cov}(G,Y)\ne 0$.

## Sources

- A. L. Price, N. J. Patterson, R. M. Plenge, M. E. Weinblatt, N. A. Shadick and D. Reich, "Principal components analysis corrects for stratification in genome-wide association studies", Nature Genetics 38 (2006), 904–909, <https://doi.org/10.1038/ng1847>.
- B. Devlin and K. Roeder, "Genomic control for association studies", Biometrics 55 (1999), 997–1004, <https://doi.org/10.1111/j.0006-341X.1999.00997.x>. The identity is derived here.
