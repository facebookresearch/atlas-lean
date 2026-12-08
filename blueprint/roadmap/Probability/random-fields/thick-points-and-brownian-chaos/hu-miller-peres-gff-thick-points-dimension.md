# Hu–Miller–Peres Hausdorff dimension of thick points of the 2D GFF

For the continuum zero-boundary planar Gaussian free field $h$ normalized with $\operatorname{Var}(h_\varepsilon(x)) = \log(1/\varepsilon) + O(1)$, the set of $\gamma$-thick points almost surely has Hausdorff dimension $2 - \gamma^2/2$ for every $\gamma \in [0, 2]$ and is empty for $\gamma > 2$.

Let $D \subsetneq \mathbb{C}$ be a bounded simply connected planar domain with smooth boundary (more generally any bounded simply connected domain by conformal invariance), and let $h$ be the continuum zero-boundary Gaussian free field on $D$ with jointly continuous circle averages $h_\varepsilon(x)$ satisfying $\operatorname{Var}(h_\varepsilon(x)) = \log(1/\varepsilon) + \log\operatorname{CR}(x; D)$.

1. **Exact Hausdorff dimension for $\gamma \in [0, 2]$:** For every $\gamma \in [0, 2]$, almost surely,

$$
\dim_{\mathcal{H}}\!\left(\mathcal{T}_\gamma^{\mathrm{GFF}}(D)\right) = 2 - \frac{\gamma^2}{2},
$$

and the same Hausdorff dimension $2 - \gamma^2/2$ holds for the $\limsup$-thick point set $\{x \in D : \limsup_{\varepsilon \downarrow 0} h_\varepsilon(x)/\log(1/\varepsilon) \ge \gamma\}$.

2. **Maximal thickness threshold $\gamma_c = 2$:** Almost surely,

$$
\sup_{x \in D} \limsup_{\varepsilon \downarrow 0} \frac{h_\varepsilon(x)}{\log(1/\varepsilon)} = 2,
$$

and for every $\gamma > 2$, the set $\{x \in D : \limsup_{\varepsilon \downarrow 0} h_\varepsilon(x)/\log(1/\varepsilon) \ge \gamma\}$ is almost surely empty. In the Hu–Miller–Peres parameterization $a = \gamma^2 / 2 \in [0, 2]$ (for $F = (2\pi)^{-1/2} h$ with growth $\sqrt{a/\pi}\log(1/r)$), this states $\dim_{\mathcal{H}}(T(a; D)) = 2 - a$ a.s. for $0 \le a \le 2$ and $T(a; D) = \emptyset$ a.s. for $a > 2$.

## Expansion

Break this thick-point Hausdorff dimension theorem into intermediate results:

1. **Joint modulus of continuity of circle averages:** Quantify the uniform Hölder continuity of $(x, \varepsilon) \mapsto h_\varepsilon(x)$ on compact subsets of $D \times (0, \infty)$ to pass from a discrete grid of centers and dyadic radii to all $x \in D$ and continuous $\varepsilon \downarrow 0$.
2. **Upper bound via Gaussian tail and covering:** Use $\mathbb{P}(h_\varepsilon(x) \ge \gamma\log(1/\varepsilon)) \le C \varepsilon^{\gamma^2/2}$ on an $\varepsilon$-net of $O(\varepsilon^{-2})$ balls together with Borel–Cantelli to prove $\dim_{\mathcal{H}}(\mathcal{T}_\gamma^{+}(D)) \le 2 - \gamma^2/2$ and emptiness for $\gamma > 2$.
3. **Barrier-constrained multiscale second-moment method (lower bound):** Restrict to perfectly thick points whose radial Brownian motion $t \mapsto h_{e^{-t}}(x)$ remains below a linear barrier $\gamma t + M$ while ending near $\gamma t$; bound pairwise correlations at the branching scale $|x - y|$ using independence of circle-average increments on disjoint annuli.
4. **Frostman energy integral and exact-limit upgrade:** Apply Frostman's lemma to the resulting barrier-weighted measures to obtain $\dim_{\mathcal{H}}(\mathcal{T}_\gamma^{\mathrm{GFF}}(D)) \ge 2 - \gamma^2/2$.

## Depends on

- [Thick points of the planar Gaussian free field](thick-points-of-planar-gff.md)
- [Circle averages of the planar GFF](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md)
- [Hausdorff measure](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md)

## Proof depends on

- [Thick points of the planar Gaussian free field](thick-points-of-planar-gff.md)
- [Domain Markov property of the continuum GFF](../gaussian-free-field/continuum-gff-domain-markov-property.md)
- [Circle averages of the planar GFF](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md)
- [Hausdorff measure](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md)

## Sources

- X. Hu, J. Miller, and Y. Peres, *Thick points of the Gaussian free field*, Ann. Probab. 38 (2010), 896–926, [Project Euclid](https://doi.org/10.1214/09-AOP498), Theorem 1.1.
- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge Univ. Press (2025), [Cambridge University Press](https://doi.org/10.1017/9781009405492), Chapter 3.
