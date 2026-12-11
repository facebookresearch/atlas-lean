# Nonlocal Poincaré–Friedrichs inequality

On a bounded open domain $\Omega \subset \mathbb{R}^d$, every function in the volume-constrained nonlocal energy space $V_{\delta,c}(\Omega \cup \Omega_{\mathcal{I}})$ obeys an $L^2$ Poincaré–Friedrichs bound controlled by its nonlocal energy seminorm, with a constant uniform in $\delta \in (0, \delta_0]$ under standard kernel rescaling.

Let $d \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a bounded connected open domain, let $\delta > 0$, and let $\widehat{\Omega} = \Omega \cup \Omega_{\mathcal{I}}$ with Dirichlet volume constraint on a measurable subset $\Omega_{\mathcal{I}_d} \subseteq \Omega_{\mathcal{I}}$ satisfying $|\Omega_{\mathcal{I}_d}| > 0$.

**(1) Fixed-horizon Poincaré–Friedrichs inequality.** Suppose $\gamma_\delta(x, y) = \tilde{\gamma}_\delta(|x - y|) \ge 0$ is a measurable radial kernel supported in $|x - y| \le \delta$ for which there exist constants $\varepsilon \in (0, \delta]$ and $c_0 > 0$ such that $\tilde{\gamma}_\delta(r) \ge c_0$ for a.e. $r \in (0, \varepsilon)$, and suppose $\operatorname{dist}(\Omega, \Omega_{\mathcal{I}_d}) < \varepsilon$ (automatic when $\Omega_{\mathcal{I}_d} = \Omega_{\mathcal{I}}$). Then there exists $C_\delta > 0$, independent of $u$, such that for every $u \in V_{\delta, c}(\widehat{\Omega})$,

$$
\|u\|_{L^2(\Omega)} \le C_\delta \,|u|_{V_\delta(\widehat{\Omega})}.
$$

When $\Omega_{\mathcal{I}_d} = \Omega_{\mathcal{I}}$, $|\cdot|_{V_\delta(\widehat{\Omega})}$ is therefore an equivalent Hilbert norm on $V_{\delta, c}(\widehat{\Omega})$.

**(2) Uniform-in-horizon Poincaré–Friedrichs inequality.** Suppose $\Omega_{\mathcal{I}_d} = \Omega_{\mathcal{I}}$ and $\gamma_\delta(x, y) = \delta^{-(d+2)} \gamma(|x - y| / \delta)$, where $\gamma : [0, \infty) \to [0, \infty)$ is measurable, supported on $[0, 1]$, and satisfies

$$
0 < \int_{\mathbb{R}^d} |z|^2 \gamma(|z|)\,dz < \infty.
$$

Then there exist $\delta_0 > 0$ and a constant $C > 0$ independent of both $u$ and $\delta$ such that for all $\delta \in (0, \delta_0]$ and all $u \in V_{\delta, c}(\widehat{\Omega})$,

$$
\|u\|_{L^2(\Omega)} \le C \,|u|_{V_\delta(\widehat{\Omega})}.
$$

## Depends on

- [Nonlocal energy space and volume-constrained subspace](nonlocal-energy-space-and-volume-constraints.md)

## Proof depends on

- [Nonlocal energy space and volume-constrained subspace](nonlocal-energy-space-and-volume-constraints.md)

## Sources

- [Q. Du, M. Gunzburger, R. B. Lehoucq and K. Zhou, *Analysis and Approximation of Nonlocal Diffusion Problems with Volume Constraints*, SIAM Review 54(4) (2012), 667–696](https://doi.org/10.1137/110833294), Proposition 4.1 and Lemma 4.3.
- [A. C. Ponce, *An estimate in the spirit of Poincaré's inequality*, J. Eur. Math. Soc. 6(1) (2004), 1–15](https://doi.org/10.4171/jems/1), Theorem 1.1.
- [Q. Du, *Nonlocal Modeling, Analysis, and Computation*, CBMS-NSF Regional Conference Series in Applied Mathematics 94, SIAM, 2019](https://doi.org/10.1137/1.9781611975628), Chapter 2, Theorems 2.3 and 2.5.
