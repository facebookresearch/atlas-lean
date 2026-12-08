# Equatorial vanishing obstruction for degree-p rank-one spikes (p >= 3)

Because a homogeneous degree-$p$ rank-one spike $\lambda \langle \sigma, u\rangle^p$ ($p \ge 3$) has vanishing spherical gradient and Hessian everywhere on the equator $\langle \sigma, u\rangle = 0$, fixed-$\lambda$ spikes leave exponentially many uninformative equatorial local maxima in expectation.

Consider the spiked spherical $p$-spin landscape $f(\sigma) = \lambda \langle \sigma, u\rangle^p + (2N)^{-1/2} \langle \mathbf{W}, \sigma^{\otimes p}\rangle$ on $S^{N-1}(1)$ for any integer $p \ge 3$ and any fixed $N$-independent signal-to-noise ratio $\lambda > 0$.

**Theorem (Worked hypothesis-removal check, Part 2: equatorial obstruction for $p \ge 3$).**

1. (Vanishing derivatives on the equator.) Let $s(\sigma) := \lambda \langle \sigma, u\rangle^p$ on $S^{N-1}(1)$, and let $m = \langle \sigma, u\rangle$. At every point $\sigma$ on the equator $\mathcal{E} := \{\sigma \in S^{N-1}(1) : \langle \sigma, u\rangle = 0\}$, because $p \ge 3$ implies $p - 1 \ge 2$ and $p - 2 \ge 1$:

$$
s(\sigma) = \lambda m^p\big|_{m = 0} = 0,
\qquad
\nabla_{\mathbb{S}} s(\sigma) = \lambda p m^{p - 1} P_\sigma u\big|_{m = 0} = 0,
\qquad
\nabla_{\mathbb{S}}^2 s(\sigma) = \lambda p(p - 1) m^{p - 2} P_\sigma u u^\top P_\sigma - p \lambda m^p I_{N - 1}\big|_{m = 0} = 0.
$$

2. (Invariant positive equatorial complexity for all fixed $\lambda > 0$.) Consequently, in the Kac–Rice complexity formulas of Ben Arous–Mei–Montanari–Nica (2019), setting $m = 0$ eliminates every $\lambda$-dependent term identically: $\theta(0) = 0$, $p \lambda^2 m^{2p-2}(1 - m^2)\big|_{m=0} = 0$, and $\lambda m^p\big|_{m=0} = 0$. Therefore, for every fixed $\lambda > 0$ and every $p \ge 3$,

$$
S_\star(0) = \frac{1}{2}\log(p - 1) > 0,
\qquad
S_0(0) = \frac{1}{2}\log(p - 1) - \frac{p - 2}{p} > 0.
$$

In particular, at $p = 3$, for every fixed $\lambda > 0$ (even $\lambda \gg \lambda_c(3) = \sqrt{2/3}$), the annealed (expected-count) equatorial local-maximum complexity remains $S_0(0) = \frac{1}{2}\log 2 - \frac{1}{3} \approx 0.01324 > 0$, supported for large $\lambda$ on a shrinking equatorial band of width $\Theta(\lambda^{-1/(p-2)}) = \Theta(\lambda^{-1})$.

3. (Why $p \ge 3$ differs from $p = 1$ and $p = 2$.) For $p = 1$ (linear external field), $\nabla_{\mathbb{S}} s(\sigma) = h P_\sigma u$ has norm $h > 0$ at $m = 0$, enabling global topological trivialization across the equator at constant $h$. For $p = 2$, $\nabla_{\mathbb{S}}^2 s(\sigma) = 2\lambda P_\sigma u u^\top P_\sigma \neq 0$ at $m = 0$, and the landscape is already trivial ($2N$ critical points). Only for $p \ge 3$ does the rank-one spike vanish to second order on the equator.

## Depends on

- [Riemannian gradient and Hessian on the sphere](../kac-rice-and-random-landscapes/riemannian-gradient-and-hessian-on-the-sphere.md): spherical gradient and Hessian of homogeneous degree-$p$ functions
- [Spiked tensor conditional Hessian as a rank-one GOE perturbation](../kac-rice-and-random-landscapes/spiked-hessian-rank-one-goe-perturbation.md): exact $\lambda$-dependence of gradient penalty and Hessian perturbation $\theta(m) \propto m^{p-2}$
- [Ben Arous–Mei–Montanari–Nica spiked tensor landscape complexity and SNR threshold](../kac-rice-and-random-landscapes/ben-arous-mei-montanari-nica-spiked-tensor-complexity.md): spiked-tensor complexity functions $S_\star(m, x)$ and $S_0(m, x)$
- [Informative-cap trivialization of the spiked 3-spin landscape above lambda_c(3)](spiked-p3-informative-cap-trivialization.md): contrast with informative-cap trivialization for $m \ge m_c(\lambda, 3)$

## Proof depends on

- [Spiked tensor conditional Hessian as a rank-one GOE perturbation](../kac-rice-and-random-landscapes/spiked-hessian-rank-one-goe-perturbation.md): direct evaluation of gradient penalty and $\theta(m)$ at $m = 0$ when $p \ge 3$
- [Ben Arous–Mei–Montanari–Nica spiked tensor landscape complexity and SNR threshold](../kac-rice-and-random-landscapes/ben-arous-mei-montanari-nica-spiked-tensor-complexity.md): continuity of $S_\star(m), S_0(m)$ at $m = 0$ and positivity of $\frac{1}{2}\log(p-1) - \frac{p-2}{p}$

## Sources

- G. Ben Arous, S. Mei, A. Montanari, and M. Nica, "The Landscape of the Spiked Tensor Model", *Communications on Pure and Applied Mathematics* 72 (2019), 2282–2330, §1 and §2, [doi:10.1002/cpa.21861](https://doi.org/10.1002/cpa.21861).
