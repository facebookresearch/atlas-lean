# Local basin convergence of Wirtinger flow for Gaussian phase retrieval

With $m \ge c_0 n \log n$ independent Gaussian measurements, the Wirtinger flow objective satisfies the regularity condition with high probability on a constant-radius local basin around $x_0$, so Wirtinger flow started from spectral initialization converges linearly to $x_0$ up to global phase.

Let $x_0 \in \mathbb{C}^n \setminus \{0\}$ and let $a_1, \dots, a_m \in \mathbb{C}^n$ be independent complex Gaussian measurement vectors $a_j \sim \mathcal{N}(0, \frac{1}{2} I_n) + i\mathcal{N}(0, \frac{1}{2} I_n)$ with noiseless measurements $y_j = |\langle a_j, x_0 \rangle|^2$ (with the analogous theorem for real Gaussian vectors in $\mathbb{R}^n$). There exist universal constants $c_0, c_1, \varepsilon, \alpha_0, \beta_0 > 0$ such that whenever $m \ge c_0 n \log n$, with probability at least $1 - c_1 n^{-2}$:

1. The objective $f$ satisfies the regularity condition $\mathrm{RC}(\alpha, \beta, \varepsilon)$ on the basin $E(\varepsilon)$ with $\alpha = \alpha_0 / \|x_0\|_2^2$ and $\beta = \beta_0 n \|x_0\|_2^2$ (so $\alpha \beta = \alpha_0 \beta_0 n$ is scale-invariant and the step bound $\mu / \|z_0\|_2^2 \le 2 / \beta$ scales as $\mu \le c_2 / n$).
2. Starting from the spectral initialization $z_0$ (which lies in $E(\varepsilon)$ on the same high-probability event) with step size $\mu_k = \mu \le c_2 / n$, the Wirtinger flow iterates $z_{k+1} = z_k - (\mu / \|z_0\|_2^2) \nabla f(z_k)$ satisfy

$$
d_{\sim}(z_k, x_0) \le \varepsilon\,\left(1 - \frac{\mu}{c_3}\right)^{k/2} \|x_0\|_2 \qquad \text{for all } k \ge 0,
$$

reaching relative error $\eta$ in $O(n \log(1/\eta))$ iterations.

## Expansion

Decomposing this probabilistic convergence theorem into checkable steps requires: (i) proving the local curvature condition (lower-bounding $\operatorname{Re}\langle \nabla f(z), h \rangle$ via second-order Taylor expansion of the Wirtinger Hessian of $f$ near $x_0$ and matrix concentration on $m \ge c_0 n \log n$ Gaussian samples); (ii) proving the local smoothness condition (upper-bounding $\|\nabla f(z)\|_2 \le C \sqrt{n} \|x_0\|_2^2 d_\sim(z, x_0)$ on $E(\varepsilon)$ via maximum-norm bounds $\max_j \|a_j\|_2^2 = O(n)$ and restricted operator-norm estimates); and (iii) combining both with the spectral initialization theorem and the deterministic regularity-condition convergence lemma.

## Depends on

- [Wirtinger flow regularity condition and deterministic linear convergence](wirtinger-flow-regularity-condition.md)
- [Spectral initialization for phase retrieval](spectral-initialization-for-phase-retrieval.md)

## Proof depends on

- [Wirtinger flow regularity condition and deterministic linear convergence](wirtinger-flow-regularity-condition.md)
- [Spectral initialization for phase retrieval](spectral-initialization-for-phase-retrieval.md)

## Sources

- E. J. Candès, X. Li, and M. Soltanolkotabi, *Phase retrieval via Wirtinger flow: Theory and algorithms*, IEEE Trans. Inform. Theory 61 (2015), 1985–2007, Theorem 3.3 and §7, [doi:10.1109/TIT.2015.2399924](https://doi.org/10.1109/TIT.2015.2399924).
