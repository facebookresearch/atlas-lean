# The price of privacy and the limits of LP decoding

Dwork, McSherry and Talwar proved that linear-programming decoding recovers a vector from Gaussian linear measurements even when a fixed fraction of the measurements is arbitrarily corrupted and the rest are slightly perturbed, which makes inaccurate curators blatantly non-private.

**Theorem (Dwork–McSherry–Talwar, 2007).** Let $\Phi$ be the standard normal distribution function and put $\rho^* = 2(1 - \Phi(\sqrt{2 \ln 2})) \approx 0.239$, the fraction of the largest coordinates of a standard Gaussian vector that carries half of its expected $\ell_1$ mass. For every $\delta$ with $0 < \delta < \rho^*$ there are constants $c_\delta \ge 1$ and $C_\delta > 0$ such that the following holds for all $n \ge 1$ and $m \ge c_\delta n$. Let $A$ be an $m \times n$ matrix with independent standard Gaussian entries. With probability at least $1 - e^{-\Omega(n)}$ over $A$, simultaneously for every $x \in \mathbb{R}^n$, every $\alpha \ge 0$ and every $e \in \mathbb{R}^m$ such that at most $(\rho^* - \delta) m$ coordinates of $e$ are arbitrary and all other coordinates satisfy $\lvert e_i \rvert \le \alpha$, every minimizer $\hat x$ of $\lVert (A x + e) - A z \rVert_1$ over $z \in \mathbb{R}^n$ satisfies $\lVert \hat x - x \rVert_2 \le C_\delta \alpha$. Consequently, for $x \in \{0,1\}^n$, rounding each coordinate of $\hat x$ to the nearer of $0$ and $1$ produces a vector at Hamming distance at most $4 C_\delta^2 \alpha^2$ from $x$, which is $o(n)$ whenever $\alpha = o(\sqrt n)$: a curator answering $m = c_\delta n$ random Gaussian-weighted sum queries with error at most $\alpha = o(\sqrt n)$ on all but a $(\rho^* - \delta)$ fraction of them, and arbitrarily on the rest, allows reconstruction of all but $o(n)$ bits of a binary database.

## Expansion

The core lemma is an $\ell_1$ robustness property of Gaussian matrices: with probability $1 - e^{-\Omega(n)}$, for every nonzero $z$ and every set $T$ of at most $(\rho^* - \delta) m$ rows, $\lVert (A z)_{T^c} \rVert_1 - \lVert (A z)_T \rVert_1 \ge \gamma_\delta\, m \lVert z \rVert_2$ for some $\gamma_\delta > 0$. It is proved by computing the expectation for a fixed unit vector (where the threshold $\rho^*$ arises exactly), applying concentration, and taking a union bound over a net of the unit sphere; the slack $\delta$ determines the sampling constant $c_\delta$. Given the property, write $\hat x = x + z$; optimality gives $\lVert e - A z \rVert_1 \le \lVert e \rVert_1$, and splitting the coordinates into the corrupted set $T$ and its complement yields $\lVert (A z)_{T^c} \rVert_1 - \lVert (A z)_T \rVert_1 \le 2 \alpha m$, hence $\lVert z \rVert_2 \le 2\alpha/\gamma_\delta$. Rounding error at a coordinate requires $\lvert z_i \rvert \ge 1/2$, and at most $4 \lVert z \rVert_2^2$ coordinates can satisfy this.

Key unstated prerequisites needed before this node is ready for formalization:

- The $\ell_1$ robustness property of Gaussian matrices, including the computation of the threshold $\rho^*$ from the half-normal distribution.
- Concentration of $\ell_1$ norms of Gaussian vectors and $\varepsilon$-nets on the sphere.
- Blatant non-privacy (reconstruction of all but $o(n)$ entries) and the rounding argument from an $\ell_2$ error bound.

## Depends on

- [Dinur–Nissim reconstruction attack](../differential-privacy/dinurnissim-reconstruction-attack.md)

## Proof depends on

- [Reconstruction from linearly many random $\pm 1$ queries](reconstruction-from-random-queries.md)

## Sources

- C. Dwork, F. McSherry and K. Talwar, "The price of privacy and the limits of LP decoding", Proc. 39th ACM STOC (2007), 85–94, [https://doi.org/10.1145/1250790.1250804](https://doi.org/10.1145/1250790.1250804) (the main LP-decoding theorem and the robustness lemma for Gaussian ensembles, with its privacy consequence).
