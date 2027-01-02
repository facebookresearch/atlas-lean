# Polynomial approximation of analytic activations in nonlinear random-feature matrices

In the setting of the [expected spectral moments](expected-spectral-moments-for-polynomial-activations.md) with
$\sigma_w = \sigma_x = 1$, let $f$ have zero Gaussian mean and satisfy, for constants $C_f, c_f, A_0 > 0$,

$$\sup_{x \in [-A, A]} |f^{(n)}(x)| \le C_f A^{c_f n} \qquad (A > A_0,\ n \in \mathbb N).$$

For $k \ge 0$ let $P_k$ be the Gaussian-centered Taylor polynomial

$$P_k(x) = \sum_{j=1}^{k} f^{(j)}(0) \frac{x^j - j!!}{j!},$$

where $j!!$ denotes $\mathbb E[G^j]$ for a standard Gaussian $G$ ($0$ for odd $j$, and $0!! = 1$). Let $\delta_1 \in (0, \frac12)$ with $(1 + c_f)(\frac12 + \delta_1) < 1$, and let
$k = k(n_1) \ge c_0 \log n_1 / \log \log n_1$ with $c_0 > 1 / \bigl(2(1 - (1 + c_f)(\frac12 + \delta_1))\bigr)$. Then,
outside an event whose probability tends to zero faster than any power of $n_1$, the symmetric matrix

$$E = \frac{1}{\sqrt m} \begin{pmatrix} 0 & Y^{(a_{k-1})} - Y_{k-1} \\ (Y^{(a_{k-1})} - Y_{k-1})^* & 0 \end{pmatrix}, \qquad
Y^{(a)} = f\Bigl(\frac{W X}{\sqrt{n_0}}\Bigr) - a, \quad Y_j = P_j\Bigl(\frac{W X}{\sqrt{n_0}}\Bigr),$$

with $a_k = \sum_{j=0}^{k} f^{(j)}(0) \frac{j!!}{j!}$, so that $P_{k-1} + a_{k-1}$ is the Taylor polynomial of $f$ of degree at most $k - 1$, has spectral radius $\rho(E) \to 0$. Consequently the matrix
$M$ built from $f$ has the same limiting empirical eigenvalue distribution as the matrix built from $P_{k-1}$.

## Depends on

- [Expected spectral moments of nonlinear random-feature matrices with polynomial activations](expected-spectral-moments-for-polynomial-activations.md)

## Proof depends on

None.

## Expansion

A good expansion adds pages for the Taylor bound
$\sup_{x \in [-A, A]} |(f(x) - a_{k-1}) - P_{k-1}(x)| \le C_f A^{(1 + c_f) k} / k!$, the resulting bound
$\rho(E) \le C_f \sqrt{n_1}\, (\log n_1)^{k(\frac12 + \delta_1)(1 + c_f)} / k!$ on the event that every entry of
$W X / \sqrt{n_0}$ is at most $(\log n_1)^{1/2 + \delta_1}$ in absolute value, the tail bound for that event, and the
rank inequality that lets the constant shift $a_{k-1}$ change $Y$ only by a rank-one matrix.

## Sources

- L. Benigni and S. Péché, "Eigenvalue distribution of some nonlinear models of random matrices", *Electronic Journal of Probability* 26 (2021), Paper no. 150, 1–37, <https://doi.org/10.1214/21-EJP699>; read in arXiv:1904.03090v3 (13 July 2020), which arXiv links to the journal version; numbering and pages of v3: Section 4, "Proof of Theorem 2.2 for general activation function", equations (4.1)–(4.6) and the
  conclusion of the proof (pp. 25–26), with assumption (2.5) of Section 2.
