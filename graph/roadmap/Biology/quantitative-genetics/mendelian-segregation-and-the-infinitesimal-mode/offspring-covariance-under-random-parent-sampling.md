# Offspring covariance under random parent sampling

Fix a generation of $N\ge 1$ diploids with additive values $z_j\in\mathbb R$ and pedigree inbreeding
coefficients $F_j\in[0,1]$. Write $\bar z$ and $\bar F$ for their respective averages and
$\sigma^2=N^{-1}\sum_j(z_j-\bar z)^2$. All moments below are conditional on this generation.
For $N$ offspring let $P=((f_i,m_i))_{i=1}^N$ consist of $2N$ independent uniform draws from the
parents, allowing selfing. Put

$$M_i=\frac{z_{f_i}+z_{m_i}}2,\qquad H_i=\frac{F_{f_i}+F_{m_i}}2,\qquad X_i=M_i+R_i.$$

Let the real residuals $R_i$ be square-integrable with $\mathbb E[R_i\mid P]=0$, and write
$C_{ik}(P)=\operatorname{Cov}(R_i,R_k\mid P)$. They need not be independent.

Each parental draw has expected additive value $\bar z$. The midparent values $M_i$ are independent
with mean $\bar z$ and variance $\sigma^2/2$. For every $i,k$, $\mathbb E H_i=\bar F$,
$\operatorname{Cov}(M_i,R_k)=0$ and $\operatorname{Cov}(R_i,R_k)=\mathbb E C_{ik}(P)$.
The offspring values have moments

$$\mathbb E X_i=\bar z,\qquad
\operatorname{Cov}(X_i,X_k)=\mathbf 1_{\{i=k\}}\frac{\sigma^2}{2}+\mathbb E C_{ik}(P).$$

For the offspring average $\bar X=N^{-1}\sum_i X_i$ this gives

$$\mathbb E[\bar X-\bar z]=0,\qquad
\operatorname{Var}(\bar X-\bar z)=\frac{\sigma^2}{2N}+\frac{1}{N^2}\sum_{i,k}\mathbb E C_{ik}(P).$$

- Under conditional independence given $P$, the off-diagonal terms vanish. With the additive
  infinitesimal model's conditional variances $C_{ii}(P)=V_0(1-H_i)/2$ for base variance $V_0\ge0$,
  the residual contribution to the variance of the average is $V_0(1-\bar F)/(2N)$.
- For a comparison at equal marginal variance $\operatorname{Var}(R_i)=v$, the residual contribution
  is $v/N$ under conditional independence but $v$ if all $R_i$ equal one common residual. This
  comparison does not impose the parent-specific variance formula.

## Depends on

- [Inbreeding coefficient under gene dropping](../pedigree-kinship-and-inbreeding/inbreeding.md)
- [The infinitesimal model of inheritance](infinitesimal-model-definition.md)

## Proof depends on

- [Law of total expectation for a finite-valued conditioning variable](../../../Probability/moments/law-of-total-expectation-for-a-finite-partition/integral-eq-sum-measure-real-mul-integra.md)
- [Independent square-integrable variables have zero covariance](../../../Probability/moments/variances-and-covariances/covariance-of-random-variables/covariance-correlation-eq-zero-of-indep.md)
- [Variance of a finite sum](../../../Probability/moments/variances-and-covariances/variance-of-a-finite-sum/variance-sum.md)

## Expansion

Separate the moments of the sampled midparents from the covariance identity for conditionally
centred residuals. The latter must allow nonzero off-diagonal entries, including a single shared residual.

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics*, University of Washington, December 2019, §VI.3, p. 255, <https://felsenst.github.io/pgbook/pgbook.pdf> (diploid sampling convention).
- N. H. Barton, A. M. Etheridge and A. Véber, *The infinitesimal model with dominance*, [arXiv:2211.03515v3](https://arxiv.org/abs/2211.03515v3) (2023), §1, pp. 2–3, and §3, pp. 8, 10–11, (8) and Remark 3.2 (additive midparent and residual variance conventions). The listing read on 2026-12-23 records acceptance by *Genetics*.
- The offspring covariance formula and its consequences for the average, including the shared-residual comparison, are derived here.
