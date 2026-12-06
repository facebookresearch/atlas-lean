# Ghirlanda–Guerra overlap identities

In mixed $p$-spin / perturbed Sherrington–Kirkpatrick models, self-averaging of the energy density forces the asymptotic Gibbs overlap array $(R_{\ell,\ell'})$ to obey the Ghirlanda–Guerra conditional law identities for every moment $p \ge 1$.

Consider a finite-volume spin-glass Hamiltonian $H_N(\sigma) + s_N g(\sigma)$ on $\{-1, +1\}^N$, where the perturbation

$$
g(\sigma) = \sum_{p=1}^{\infty} 2^{-p}\, x_p\, g_p(\sigma)
$$

couples independent centered $p$-spin Gaussian processes $g_p$ with covariance $\mathbb{E}[g_p(\sigma^1) g_p(\sigma^2)] = R_{1,2}^p$, parameters $x_p \in [1, 2]$, and scale $s_N = N^\gamma$ with $1/4 < \gamma < 1/2$ (e.g. $s_N = N^{3/8}$). Because $s_N^2 / N \to 0$, the perturbation leaves the limiting free energy $F(\beta, h)$ unchanged while dominating the $O(\sqrt{N})$ free-energy fluctuations.

Let $(R_{\ell, \ell'})_{\ell, \ell' \ge 1}$ denote a subsequential weak limit in distribution of the infinite replica overlap matrix $R_{\ell, \ell'}^N = N^{-1} \sum_i \sigma_i^\ell \sigma_i^{\ell'}$ averaged over the disorder and Gibbs measure, and write $R^n = (R_{\ell, \ell'})_{1 \le \ell, \ell' \le n}$.

**Theorem (Ghirlanda–Guerra, 1998; Panchenko, 2013).** Averaging over the perturbation parameters $(x_p)_{p \ge 1}$ (and consequently along a suitable deterministic sequence $x^{(N)} \in [1, 2]^{\mathbb{N}}$), every limiting overlap array satisfies the *Ghirlanda–Guerra identities*: for every integer $n \ge 2$, every bounded measurable function $f : [-1, 1]^{n \times n} \to \mathbb{R}$, and every integer $p \ge 1$,

$$
\mathbb{E}\big[f(R^n)\, R_{1, n+1}^p\big] = \frac{1}{n}\, \mathbb{E}[f(R^n)]\, \mathbb{E}[R_{1,2}^p] + \frac{1}{n} \sum_{\ell=2}^{n} \mathbb{E}\big[f(R^n)\, R_{1, \ell}^p\big].
$$

Equivalently, conditionally on $R^n$, the law of $R_{1, n+1}$ is the mixture $\frac{1}{n} \zeta + \frac{1}{n} \sum_{\ell=2}^n \delta_{R_{1, \ell}}$, where $\zeta$ is the marginal law of $R_{1,2}$.

## Depends on

- [Gaussian integration by parts and spin-glass interpolation derivative](gaussian-integration-by-parts-and-sk-interpolation.md): Gaussian integration by parts expressing $\mathbb{E}\langle H_{N,p} f \rangle$ in terms of overlaps
- [Guerra–Toninelli superadditivity and existence of the SK free-energy limit](guerra-toninelli-superadditivity-and-free-energy-limit.md): existence and concentration of the limiting free energy

## Proof depends on

- [Gaussian integration by parts and spin-glass interpolation derivative](gaussian-integration-by-parts-and-sk-interpolation.md): Gaussian integration by parts on the $p$-spin perturbation $H_{N,p}$
- [Guerra–Toninelli superadditivity and existence of the SK free-energy limit](guerra-toninelli-superadditivity-and-free-energy-limit.md): convexity and concentration giving $L^1$ self-averaging of $H_{N,p}/N$

## Sources

- S. Ghirlanda and F. Guerra, "General properties of overlap probability distributions in disordered spin systems. Towards Parisi ultrametricity", *Journal of Physics A* 31 (1998), 9149–9155, [doi:10.1088/0305-4470/31/46/006](https://doi.org/10.1088/0305-4470/31/46/006).
- D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer, 2013, Chapter 2, Theorem 2.13 and §3.2, [doi:10.1007/978-1-4614-6289-7](https://doi.org/10.1007/978-1-4614-6289-7).
