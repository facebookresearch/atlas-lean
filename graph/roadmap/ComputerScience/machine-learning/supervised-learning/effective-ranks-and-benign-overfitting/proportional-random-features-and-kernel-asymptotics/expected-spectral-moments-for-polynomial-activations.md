# Expected spectral moments of nonlinear random-feature matrices with polynomial activations

Let $X \in \mathbb{R}^{n_0 \times m}$ and $W \in \mathbb{R}^{n_1 \times n_0}$ be independent random matrices with i.i.d. centered entries of variances $\sigma_x^2$ and $\sigma_w^2$, whose tails satisfy, for some $\vartheta_w, \vartheta_x > 0$, $\alpha > 1$ and all $t > 0$,

$$\mathbb{P}(|W_{11}| > t) \le e^{-\vartheta_w t^\alpha}, \qquad \mathbb{P}(|X_{11}| > t) \le e^{-\vartheta_x t^\alpha}.$$

For an activation $f : \mathbb{R} \to \mathbb{R}$ let $Y = f(W X / \sqrt{n_0}) \in \mathbb{R}^{n_1 \times m}$, applied entrywise, and $M = \frac1m Y Y^* \in \mathbb{R}^{n_1 \times n_1}$, with eigenvalues $\lambda_1, \dots, \lambda_{n_1}$ and [empirical spectral measure](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/empirical-spectral-measure-herm.md) $\mu_{n_1}$. The dimensions grow with $n_0 / m \to \phi$ and $n_0 / n_1 \to \psi$ for constants $\phi, \psi > 0$. The activation has zero Gaussian mean,

$$\int f(\sigma_w \sigma_x x) \frac{e^{-x^2/2}}{\sqrt{2\pi}} \, dx = 0,$$

and its two Gaussian parameters are

$$\theta_1(f) = \int f(\sigma_w \sigma_x x)^2 \frac{e^{-x^2/2}}{\sqrt{2\pi}} \, dx, \qquad \theta_2(f) = \Bigl(\sigma_w \sigma_x \int f'(\sigma_w \sigma_x x) \frac{e^{-x^2/2}}{\sqrt{2\pi}} \, dx\Bigr)^2.$$

Let $f(x) = \sum_{k=1}^{K} \frac{a_k}{k!} \bigl(x^k - k!!\, \mathbf 1_{k \text{ even}}\bigr)$ be a polynomial with zero
Gaussian mean, where $k!!$ denotes $\mathbb E[G^k]$ for a standard Gaussian $G$ ($0$ for odd $k$), and whose degree may grow with $n_1$ as $K = O(\log n_1 / \log \log n_1)$. Then for every fixed
$q \ge 1$ the expected moments of $\mu_{n_1}$ satisfy

$$\mathbb E\Bigl[\frac{1}{n_1} \operatorname{Tr} M^q\Bigr] = \sum_{I_i, I_j = 0}^{q} \sum_{b=0}^{\min(q,\, I_i + I_j + 1)}
\mathcal{A}(q, I_i, I_j, b)\, \theta_1(f)^b\, \theta_2(f)^{q-b}\, \psi^{I_i + 1 - q}\, \phi^{I_j}\, (1 + o(1)),$$

where $\mathcal{A}(q, I_i, I_j, b)$ counts [admissible coincidence graphs](admissible-coincidence-graphs.md).

## Depends on

- [Admissible coincidence graphs](admissible-coincidence-graphs.md)
- [Empirical spectral measure of a Hermitian matrix](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/empirical-spectral-measure-herm.md)

## Proof depends on

None.

## Expansion

A good expansion splits the moment computation of Section 3 into pages: the expansion of
$\frac{1}{n_1} \mathbb E \operatorname{Tr} M^q$ as a sum over coincidence graphs whose edges carry monomials of the
entries (Section 3.1.1); for an odd monomial, the contribution of the simple cycle of length $2q$ (Lemma 3.6), of
all admissible graphs (Lemma 3.7) and the bound on the non-admissible graphs (Lemma 3.9); the even monomials
(Section 3.2) and general polynomials (Section 3.3); and the passage from bounded entries to the tails above
(Section 3.5). The source first proves the
statement for entries bounded by a constant and then replaces the moment bounds of the error terms by
$\mathbb E|X_{11}|^k, \mathbb E|W_{11}|^k \le C^k k^{k/\alpha}$.

## Sources

- L. Benigni and S. Péché, "Eigenvalue distribution of some nonlinear models of random matrices", *Electronic Journal of Probability* 26 (2021), Paper no. 150, 1–37, <https://doi.org/10.1214/21-EJP699>; read in arXiv:1904.03090v3 (13 July 2020), which arXiv links to the journal version; numbering and pages of v3: Section 2 (the model, equations (2.1)–(2.4), (2.6)–(2.8)), Theorem 3.5 (p. 8) and Section 3.5 (p. 23), and,
  for the meaning of $j!!$, Section 4 (p. 25).
