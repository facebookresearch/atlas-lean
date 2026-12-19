# Agnostically learning halfspaces by l1 polynomial regression

Under uniform distributions on the sphere or cube, or log-concave marginals, $\ell_1$ polynomial regression agnostically learns halfspaces to error $\operatorname{opt} + \epsilon$ in time $n^{f(\epsilon)}$.

Let $\mathcal{D}$ be a distribution on $\mathbb{R}^n \times \{\pm 1\}$ whose marginal $\mathcal{D}_X$ is uniform on the unit sphere $S^{n-1}$, uniform on $\{\pm 1\}^n$, or (in the extension) isotropic log-concave, and let $\operatorname{opt} = \min_{h}\Pr_{\mathcal{D}}[h(x) \ne y]$ over halfspaces $h$.

**Theorem (Kalai-Klivans-Mansour-Servedio).** For every $\epsilon, \delta \in (0,1)$, the $\ell_1$ polynomial regression algorithm, which fits a polynomial $p$ of degree $d$ minimizing $\frac{1}{m}\sum_i |p(x_i) - y_i|$ and outputs $\operatorname{sign}(p(x) - t)$ for the best threshold $t$, outputs with probability at least $1 - \delta$ a hypothesis with error at most $\operatorname{opt} + \epsilon$, using degree $d = O(1/\epsilon^{4})$ and time and sample complexity $n^{O(1/\epsilon^{4})}\log(1/\delta)$ for the uniform distributions on the sphere and cube, and $n^{f(\epsilon)}$ for log-concave marginals. More generally, any concept class whose members are approximated in $L_1(\mathcal{D}_X)$ within $\epsilon$ by degree-$d$ polynomials is agnostically learnable in time $n^{O(d)}$.

## Expansion

The general principle: if every concept $c$ has a degree-$d$ polynomial $p_c$ with $\mathbb{E}|p_c(x) - c(x)| \le \epsilon$, then $\ell_1$ regression over degree-$d$ polynomials finds $p$ with $\mathbb{E}|p - y| \le 2\operatorname{opt} + \epsilon$-type bounds, and choosing the best threshold converts this into a classifier with error $\operatorname{opt} + \epsilon$ via a randomized-rounding averaging argument. The approximation of halfspaces under the uniform and log-concave distributions uses Hermite or Fourier concentration (noise sensitivity of halfspaces). A good expansion adds pages for $L_1$ polynomial approximation of halfspaces and the thresholding argument.

## Depends on

- [VC dimension of halfspaces](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vc-dimension-of-halfspaces.md)
- [Learners and agnostic PAC learnability](../../agnostic-pac-learning-and-uniform-convergence/learners-and-agnostic-pac-learnability.md)

## Proof depends on

- [The low-degree algorithm learns classes with small Fourier weight above degree t](../../../../../TheoryOfComputation/circuit-complexity/learning-under-the-uniform-distribution/low-degree-algorithm.md)
- [VC dimension of halfspaces](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vc-dimension-of-halfspaces.md)

## Sources

- Adam Tauman Kalai, Adam R. Klivans, Yishay Mansour, Rocco A. Servedio, *Agnostically learning halfspaces*, SIAM Journal on Computing 37(6) (2008), Theorems 1 and 5 and Section 3 (agnostic learning of halfspaces by polynomial regression). <https://doi.org/10.1137/060649057>
