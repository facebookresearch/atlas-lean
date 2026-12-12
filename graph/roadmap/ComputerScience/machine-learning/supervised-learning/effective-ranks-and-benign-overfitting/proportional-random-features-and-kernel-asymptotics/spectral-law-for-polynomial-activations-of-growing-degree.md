# Limiting spectral law for polynomial activations of growing degree

In the setting of the [expected spectral moments](expected-spectral-moments-for-polynomial-activations.md), let
$(f_{n_1})$ be polynomial activations with zero Gaussian mean whose degrees are $O(\log n_1 / \log \log n_1)$, and
suppose that $\theta_1(f_{n_1}) \to \theta_1$ and $\theta_2(f_{n_1}) \to \theta_2$. Let $\mu$ be the probability
measure whose moments are the numbers $\mathfrak m_q$ of the
[limiting spectral law for a fixed polynomial](spectral-law-for-polynomial-activations.md), formed with $\theta_1$
and $\theta_2$ in place of $\theta_1(f)$ and $\theta_2(f)$. Then the empirical eigenvalue distribution of the matrix
$M$ built from $f_{n_1}$ converges weakly to $\mu$ almost surely, and the Stieltjes transform of $\mu$ satisfies the
fixed-point equation of that page with $\theta_1$ and $\theta_2$.

## Depends on

- [Limiting spectral law of nonlinear random-feature matrices with polynomial activations](spectral-law-for-polynomial-activations.md)

## Proof depends on

- [Expected spectral moments of nonlinear random-feature matrices with polynomial activations](expected-spectral-moments-for-polynomial-activations.md)
- [Concentration of spectral moments of nonlinear random-feature matrices](concentration-of-spectral-moments-for-polynomial-activations.md)
- [Limiting spectral law of nonlinear random-feature matrices with polynomial activations](spectral-law-for-polynomial-activations.md)

## Expansion

This is the form of the polynomial case that the approximation step of Section 4 uses, for the Gaussian-centered
Taylor polynomials $P_k$ with $k$ of order $\log n_1 / \log \log n_1$. A good expansion derives it from the
expected-moment asymptotics, which allow the degree to grow, with relative error $o(1)$; the continuity of the
weighted cactus counts in $\theta_1$ and $\theta_2$; and the variance bound, whose factor $(q^2 K^2 + q^4)$ still
leaves it summable, through Chebyshev's inequality and the Borel–Cantelli lemma.

## Sources

- L. Benigni and S. Péché, "Eigenvalue distribution of some nonlinear models of random matrices", *Electronic Journal of Probability* 26 (2021), Paper no. 150, 1–37, <https://doi.org/10.1214/21-EJP699>; read in arXiv:1904.03090v3 (13 July 2020), which arXiv links to the journal version; numbering and pages of v3: Theorem 3.5 and the paragraph after it, which allow the degree to grow "as in (3.1)" because "this bound
  is enough for the polynomial approximation we need later" (p. 8), Lemma 3.10 (p. 21), and Section 4, where the
  limit for the matrix built from $P_k$ is used (pp. 25–26).
