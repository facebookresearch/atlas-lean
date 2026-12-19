# Limiting spectral law for the Taylor polynomials of an analytic activation

In the setting of the [expected spectral moments](expected-spectral-moments-for-polynomial-activations.md) with
$\sigma_w = \sigma_x = 1$, let $f$ be an activation with zero Gaussian mean that satisfies the derivative bound of the
[polynomial approximation](polynomial-approximation-of-analytic-activations.md), and let $P_k$ be its
Gaussian-centered Taylor polynomials of that page, with $k = k(n_1)$ chosen as there and growing at most as
$O(\log n_1 / \log \log n_1)$. Then the empirical eigenvalue distribution of the matrix $M$ built from $P_k$ has, as
its limit, the probability measure of Benigni and Péché's Theorems 2.2–2.3 for $f$, whose Stieltjes transform
satisfies the fixed-point equation of the
[limiting spectral law for a fixed polynomial](spectral-law-for-polynomial-activations.md) with $\theta_1(f)$ and
$\theta_2(f)$.

## Depends on

- [Expected spectral moments of nonlinear random-feature matrices with polynomial activations](expected-spectral-moments-for-polynomial-activations.md)
- [Polynomial approximation of analytic activations in nonlinear random-feature matrices](polynomial-approximation-of-analytic-activations.md)
- [Limiting spectral law of nonlinear random-feature matrices with polynomial activations](spectral-law-for-polynomial-activations.md)

## Proof depends on

- [Expected spectral moments of nonlinear random-feature matrices with polynomial activations](expected-spectral-moments-for-polynomial-activations.md)
- [Concentration of spectral moments of nonlinear random-feature matrices](concentration-of-spectral-moments-for-polynomial-activations.md)
- [Limiting spectral law of nonlinear random-feature matrices with polynomial activations](spectral-law-for-polynomial-activations.md)

## Expansion

A good expansion adds the steps by which the source obtains this from Theorem 3.5, which allows the degree of the
polynomial to grow, and from Lemma 3.10.

## Sources

- L. Benigni and S. Péché, "Eigenvalue distribution of some nonlinear models of random matrices", *Electronic Journal of Probability* 26 (2021), Paper no. 150, 1–37, <https://doi.org/10.1214/21-EJP699>; read in arXiv:1904.03090v3 (13 July 2020), which arXiv links to the journal version; numbering and pages of v3: Section 4, "Now we know the limiting e.e.d. of the matrix $M_{P_k}$ constructed with the centered
  polynomial $P_k$ as activation function" (p. 26), with the choice (4.5) of $k$ (p. 26), Theorems 2.2–2.3 (p. 5), Theorem 3.5 and the
  paragraph after it, which allow the degree to grow as in (3.1) because "this bound is enough for the polynomial
  approximation we need later" (p. 8), and Lemma 3.10 (p. 21).
