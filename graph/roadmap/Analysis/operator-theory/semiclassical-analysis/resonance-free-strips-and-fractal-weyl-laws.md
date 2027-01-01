# Semiclassical resonance-free regions and fractal Weyl laws

In semiclassical scattering for $P(h) = -h^2 \Delta + V$ ($V \in C_c^\infty(\mathbb{R}^n; \mathbb{R})$), classical trapping geometry near an energy $E > 0$ dictates the size of resonance-free strips below the real axis and governs the asymptotic resonance counting law through the fractal dimension of the trapped set.

Let $K_E \subseteq p^{-1}(E)$ be the classical trapped set at energy $E > 0$ (points whose Hamilton trajectories remain bounded as $t \to \pm\infty$), and let $\operatorname{Res}(P(h))$ denote the multiset of semiclassical resonances $z$ (poles of $(P(h) - z)^{-1}$ continued from $\operatorname{Im} z > 0$ to $\operatorname{Im} z < 0$).

1. **Nontrapping logarithmic resonance-free region.** If $K_E = \emptyset$ (nontrapping at energy $E > 0$), then for every $M > 0$ there exist $\delta > 0$ and $h_0 > 0$ such that $P(h)$ has no resonances in $[E - \delta, E + \delta] - i[0, M h \log(1/h)]$ for all $h \in (0, h_0]$, with polynomial resolvent bound $O(h^{-1} e^{C |\operatorname{Im} z|/h})$.
2. **Hyperbolic spectral gap and fractal Weyl upper bound.** If $K_E$ is a compact hyperbolic trapped set of upper Minkowski dimension $2\nu + 1$, then the resonance count in a strip satisfies the Sjöstrand–Zworski fractal Weyl upper bound

$$
\#\bigl(\operatorname{Res}(P(h)) \cap ([E - c h, E + c h] - i[0, C h])\bigr) \le C' h^{-\nu}
$$

(and when the topological pressure satisfies $P(\frac{1}{2}) < 0$, there exist $\gamma > 0$ and $h_0 > 0$ such that the strip $[E - c, E + c] - i[0, \gamma h]$ is resonance-free for all $h \in (0, h_0]$).

## Expansion


The [trapped-set dimension page](trapped-set-minkowski-dimension.md) gives the tube-volume criterion used in the rank estimate (8.11) of Sjöstrand–Zworski, §8, arXiv:math/0506307v1, pp. 62–63. In that argument, upper Minkowski dimension $2\nu+1$ alone gives the rank bound with any exponent $\nu'>\nu$; pure dimension permits the endpoint $\nu'=\nu$. The remaining steps are the complex-scaling realization of resonances, the escape weights and absorbing modification, the determinant argument converting the rank estimate into a resonance count, and the separate pressure argument for the spectral gap.

## Depends on

- [Scattering resonances and resonance multiplicity](scattering-resonances-and-multiplicity.md)
- [Nontrapping semiclassical resolvent estimate](nontrapping-semiclassical-resolvent-estimate.md)
- [Upper Minkowski dimension of a semiclassical trapped set](trapped-set-minkowski-dimension.md)

## Proof depends on

- [Scattering resonances and resonance multiplicity](scattering-resonances-and-multiplicity.md)
- [Nontrapping semiclassical resolvent estimate](nontrapping-semiclassical-resolvent-estimate.md)
- [Semiclassical Weyl quantization and $h$-pseudodifferential operators](semiclassical-weyl-quantization.md)
- [Upper Minkowski dimension of a semiclassical trapped set](trapped-set-minkowski-dimension.md)

## Sources

- Johannes Sjöstrand and Maciej Zworski, "Fractal upper bounds on the density of semiclassical resonances", *Duke Mathematical Journal* **137** (2007), 381–459, [DOI: 10.1215/s0012-7094-07-13731-1](https://doi.org/10.1215/s0012-7094-07-13731-1).
- Stéphane Nonnenmacher and Maciej Zworski, "Quantum decay rates in chaotic scattering", *Acta Mathematica* **203** (2009), 149–233, [DOI: 10.1007/s11511-009-0041-z](https://doi.org/10.1007/s11511-009-0041-z).
- Semyon Dyatlov and Maciej Zworski, *Mathematical Theory of Scattering Resonances*, Graduate Studies in Mathematics 200, American Mathematical Society, 2019, Chapters 4 and 6, [DOI: 10.1090/gsm/200](https://doi.org/10.1090/gsm/200).
