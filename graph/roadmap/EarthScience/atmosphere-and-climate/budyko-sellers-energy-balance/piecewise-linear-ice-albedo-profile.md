# Piecewise-linear ice-albedo parameterization

The piecewise-linear ice-albedo profile models planetary albedo as constant below a snowball freezing threshold and above an ice-free threshold, transitioning linearly between them.

Let $T_i < T_f$ be real temperature thresholds and let $0 \le \alpha_f < \alpha_i \le 1$ be the ice-free and ice-covered planetary albedos. The **piecewise-linear ice-albedo function** $\alpha : \mathbb{R} \to [\alpha_f, \alpha_i]$ is defined by

$$
\alpha(T) =
\begin{cases}
\alpha_i, & T \le T_i, \\
\alpha_i - \dfrac{\alpha_i - \alpha_f}{T_f - T_i}(T - T_i), & T_i < T < T_f, \\
\alpha_f, & T \ge T_f.
\end{cases}
$$

The function $\alpha$ is continuous and globally Lipschitz on $\mathbb{R}$, constant outside $(T_i, T_f)$, and affine with slope $-s = -(\alpha_i - \alpha_f)/(T_f - T_i) < 0$ on $(T_i, T_f)$. In the Earth-scale benchmark used here ($T_i = -10\,^\circ\mathrm{C}$, $T_f = +10\,^\circ\mathrm{C}$, $\alpha_i = 0.6$, and $\alpha_f = 0.3$), the transition slope is $s = 0.015\,\mathrm{K}^{-1}$ and $\alpha(T) = 0.45 - 0.015\,T$ on $[-10, 10]$.

## Depends on

- [Zero-dimensional Budyko–Sellers energy-balance model](zero-dimensional-budyko-sellers-model.md)

## Proof depends on

None.

## Sources

- R. T. Pierrehumbert, *Principles of Planetary Climate*, Cambridge University Press (2010), Section 3.4, [DOI:10.1017/CBO9780511780783](https://doi.org/10.1017/CBO9780511780783).
- G. R. North and K.-Y. Kim, *Energy Balance Climate Models*, Wiley-VCH (2017), Section 2.4 (Sections 2.4.1–2.4.2), [DOI:10.1002/9783527698844](https://doi.org/10.1002/9783527698844).
