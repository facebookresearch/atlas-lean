# Exponential decay of correlations for contact Anosov flows

Every smooth contact Anosov flow on a closed connected manifold mixes exponentially fast for sufficiently regular observables: the correlation function of $C^k$ observables decays at a uniform exponential rate $O(e^{-\gamma_0 t})$ as $t \to +\infty$.

Let $M$ be a closed connected smooth manifold of dimension $2m + 1 \ge 3$, let $\varphi_t = e^{tX}$ be a smooth contact Anosov flow with contact form $\alpha$, and let $\mu$ be the normalized contact Liouville probability measure on $M$.

**Theorem (Liverani, Tsujii, Nonnenmacher–Zworski; Dolgopyat for $C^1$ foliations).** There exist constants $\gamma_0 > 0$, $C > 0$, and an integer $k \ge 1$ depending only on $(M, \alpha)$ such that for all $f, g \in C^k(M; \mathbb{C})$ and all $t \ge 0$,

$$
\left| \int_M (f \circ \varphi_t)\,g\,d\mu - \left(\int_M f\,d\mu\right)\left(\int_M g\,d\mu\right) \right| \le C e^{-\gamma_0 t} \|f\|_{C^k} \|g\|_{C^k}.
$$

The decay rate $\gamma_0 > 0$ can be chosen strictly smaller than both the high-frequency strip width $\gamma$ and $\inf\{-\operatorname{Im}\lambda : \lambda \in \operatorname{Res}(-iX) \setminus \{0\}\}$.

## Depends on

- [Zero resonance, ergodicity, and the invariant volume measure](zero-resonance-and-srb-measure.md)
- [Dolgopyat high-frequency resolvent bound for contact Anosov flows](dolgopyat-high-frequency-resolvent-bound.md)

## Proof depends on

- [Zero resonance, ergodicity, and the invariant volume measure](zero-resonance-and-srb-measure.md)
- [Dolgopyat high-frequency resolvent bound for contact Anosov flows](dolgopyat-high-frequency-resolvent-bound.md)

## Sources

- C. Liverani, *On contact Anosov flows*, Ann. of Math. (2) 159 (2004), no. 3, 1275–1312, Corollary 2.5, [DOI: 10.4007/annals.2004.159.1275](https://doi.org/10.4007/annals.2004.159.1275).
- D. Dolgopyat, *On decay of correlations in Anosov flows*, Ann. of Math. (2) 147 (1998), no. 2, 357–390, [DOI: 10.2307/121012](https://doi.org/10.2307/121012).
- M. Tsujii, *Quasi-compactness of transfer operators for contact Anosov flows*, Nonlinearity 23 (2010), no. 7, 1495–1545, [DOI: 10.1088/0951-7715/23/7/001](https://doi.org/10.1088/0951-7715/23/7/001).
- S. Nonnenmacher and M. Zworski, *Decay of correlations for normally hyperbolic trapping*, Invent. Math. 200 (2015), no. 2, 345–438, §8, [DOI: 10.1007/s00222-014-0527-y](https://doi.org/10.1007/s00222-014-0527-y).
