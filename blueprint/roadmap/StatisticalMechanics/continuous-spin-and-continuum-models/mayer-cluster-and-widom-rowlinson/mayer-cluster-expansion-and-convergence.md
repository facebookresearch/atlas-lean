# Convergence of the Mayer cluster expansion for continuum gases

For any stable pair potential with finite Mayer integral $C(\beta)$, the grand-canonical pressure $\beta p(\beta, z)$ is analytic in the disk $|z| < (e^{2\beta B + 1} C(\beta))^{-1}$ and equals the convergent Mayer series $\sum_{n\ge 1} b_n(\beta) z^n$.

Let $d \ge 1$, $\beta > 0$, and let $\Phi : \mathbb{R}^d \to (-\infty, +\infty]$ be an even measurable pair potential that is stable with constant $B \ge 0$ and satisfies $C(\beta) = \int_{\mathbb{R}^d} |e^{-\beta \Phi(x)} - 1|\,dx < \infty$ (and tempered so the thermodynamic limit exists). Let $\varphi_n^T$ be the Ursell functions and $b_n(\beta)$ the Mayer cluster integrals.

**Theorem (Penrose, 1963; Ruelle, 1963, 1969).**

1. (Tree-graph bound on Ursell functions.) For every $n \ge 1$, the integrated Ursell function satisfies the absolute bound

$$
\int_{(\mathbb{R}^d)^{n-1}} |\varphi_n^T(0, x_2, \dots, x_n)|\, dx_2 \cdots dx_n \le e^{2\beta B (n - 1)}\, n^{n-2}\, C(\beta)^{n-1}.
$$

2. (Analyticity and convergent cluster expansion.) Define the convergence radius $R(\beta) = \big(e^{2\beta B + 1} C(\beta)\big)^{-1}$ (interpreted as $+\infty$ if $C(\beta) = 0$). For every bounded measurable $\Lambda \subset \mathbb{R}^d$ of positive Lebesgue volume $|\Lambda| > 0$ and every complex activity $z \in \mathbb{C}$ with $|z| < R(\beta)$, $\Xi_\Lambda(\beta, z) \neq 0$ and, with $\log \Xi_\Lambda(\beta, \cdot)$ the branch of the logarithm on the disk that vanishes at $z = 0$,

$$
\frac{1}{|\Lambda|} \log \Xi_\Lambda(\beta, z) = \sum_{n=1}^{\infty} \frac{z^n}{n!\, |\Lambda|} \int_{\Lambda^n} \varphi_n^T(x_1, \dots, x_n)\, dx_1 \cdots dx_n
$$

converges absolutely and uniformly in $\Lambda$. In the Van Hove thermodynamic limit,

$$
\beta p(\beta, z) = \sum_{n=1}^{\infty} b_n(\beta)\, z^n
$$

is analytic on $|z| < R(\beta)$, proving absence of phase transitions at sufficiently low activity.

## Depends on

- [Continuum grand-canonical partition function and grand potential](../../ensembles-and-thermodynamic-limit/ensembles-and-equivalence/grand-canonical-ensemble-and-grand-potential.md): finite-volume grand-canonical partition function $\Xi_\Lambda(\beta, z)$
- [Ruelle stability, superstability, and temperedness of pair potentials](../../ensembles-and-thermodynamic-limit/ruelle-thermodynamic-limit/ruelle-stability-and-temperedness.md): stability constant $B \ge 0$ of $\Phi$
- [Mayer f-function and Ursell cluster functions](mayer-f-function-and-ursell-functions.md): Mayer $f$-function, $C(\beta)$, Ursell functions $\varphi_n^T$, and $b_n(\beta)$
- [Ruelle's theorem on existence of thermodynamic pressure](../../ensembles-and-thermodynamic-limit/ruelle-thermodynamic-limit/ruelle-existence-of-thermodynamic-pressure.md): existence of the infinite-volume grand-canonical pressure $p(\beta, z)$

## Proof depends on

- [Mayer f-function and Ursell cluster functions](mayer-f-function-and-ursell-functions.md): connected-graph decomposition of $\log \Xi_\Lambda$
- [Ruelle stability, superstability, and temperedness of pair potentials](../../ensembles-and-thermodynamic-limit/ruelle-thermodynamic-limit/ruelle-stability-and-temperedness.md): Ruelle's stability inequality giving a vertex with $\sum_{j \neq i} \Phi(x_i - x_j) \ge -2B$ for the Penrose/Brydges tree-graph bound
- [Ruelle's theorem on existence of thermodynamic pressure](../../ensembles-and-thermodynamic-limit/ruelle-thermodynamic-limit/ruelle-existence-of-thermodynamic-pressure.md): thermodynamic limit of finite-volume pressures

## Sources

- O. Penrose, "Convergence of fugacity expansions for fluids and lattice gases", *Journal of Mathematical Physics* 4 (1963), 1312–1320, [doi:10.1063/1.1703906](https://doi.org/10.1063/1.1703906).
- D. Ruelle, "Correlation functions of classical gases", *Annals of Physics* 25 (1963), 109–120, [doi:10.1016/0003-4916(63)90336-1](https://doi.org/10.1016/0003-4916(63)90336-1).
- D. Ruelle, *Statistical Mechanics: Rigorous Results*, W. A. Benjamin, 1969, Chapter 4, Theorem 4.2.3 and §4.4, [doi:10.1142/4090](https://doi.org/10.1142/4090).
