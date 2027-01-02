# Fixed-width shallow approximation of polynomials

Fix a positive integer $q$, a nonnegative integer $d$ and an infinitely differentiable nonpolynomial activation $\sigma:\mathbb R\to\mathbb R$. Set $R=\binom{q+d}{d}$.

For every real polynomial $p$ in $q$ variables of total degree at most $d$ and every $\eta>0$, there exists a network $P\in S_{R,q}(\sigma)$ such that

$$
\max_{x\in[-1,1]^q}|p(x)-P(x)|<\eta.
$$

The coefficients may vary with $\eta$; the number of hidden units is fixed by $q$ and $d$.

## Depends on

- [Shallow ridge-network class with a fixed number of units](shallow-ridge-network-class.md)

## Proof depends on

None.

## Expansion

Separate the representation of multivariate polynomials by powers of linear forms from the approximation of univariate polynomials by translates and dilates of $\sigma$. Track the number of summands in the multivariate construction to obtain the stated width.

## Sources

- T. Poggio, H. Mhaskar, L. Rosasco, B. Miranda, and Q. Liao, *Why and when can deep-but not shallow-networks avoid the curse of dimensionality: a review*, International Journal of Automation and Computing 14(5) (2017), 503–519, read as [arXiv:1611.00740v5](https://arxiv.org/abs/1611.00740v5), §3.2, cube, norm and network class, §3.3, Corollary 1 and the definition of the polynomial space immediately above it (PDF p. 5); Appendix §4.1, (25)–(27) and (29), for the expansion (PDF p. 18).
