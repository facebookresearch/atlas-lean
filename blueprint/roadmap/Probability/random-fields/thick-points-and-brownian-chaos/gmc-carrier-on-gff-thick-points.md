# Thick-point carrier of subcritical 2D Gaussian multiplicative chaos

For every $\gamma \in (0, 2)$, the subcritical Gaussian multiplicative chaos measure $M_\gamma$ of the 2D Gaussian free field is almost surely supported on the set of $\gamma$-thick points $\mathcal{T}_\gamma^{\mathrm{GFF}}(D)$, hence singular with respect to Lebesgue measure with Hausdorff dimension $2 - \gamma^2/2$.

Let $D \subsetneq \mathbb{C}$ be a bounded simply connected planar domain, let $h$ be the continuum zero-boundary Gaussian free field on $D$ with circle averages $h_\varepsilon(x)$, and for $\gamma \in (0, 2)$ let $M_\gamma$ be the subcritical Gaussian multiplicative chaos measure $M_\gamma(dx) = \lim_{\varepsilon \downarrow 0} \exp(\gamma h_\varepsilon(x) - \frac{\gamma^2}{2}\operatorname{Var}(h_\varepsilon(x)))\,dx$.

1. **Thick-point support:** Almost surely, $M_\gamma$ assigns full mass to the $\gamma$-thick point set $\mathcal{T}_\gamma^{\mathrm{GFF}}(D)$:

$$
M_\gamma\!\left(D \setminus \mathcal{T}_\gamma^{\mathrm{GFF}}(D)\right) = 0.
$$

2. **Singularity and exact dimension:** In particular, for every $\gamma \in (0, 2)$, $M_\gamma$ is almost surely mutually singular with respect to two-dimensional Lebesgue measure, carries no atoms, and has exact Hausdorff dimension $2 - \gamma^2/2$ (meaning $M_\gamma$ is supported on a Borel set of Hausdorff dimension $2 - \gamma^2/2$ while assigning measure $0$ to every Borel set of Hausdorff dimension strictly less than $2 - \gamma^2/2$).

## Depends on

- [Thick points of the planar Gaussian free field](thick-points-of-planar-gff.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](../gaussian-multiplicative-chaos/kahane-gaussian-multiplicative-chaos-existence.md)
- [Hu–Miller–Peres Hausdorff dimension of thick points of the 2D GFF](hu-miller-peres-gff-thick-points-dimension.md)

## Proof depends on

- [Thick points of the planar Gaussian free field](thick-points-of-planar-gff.md)
- [Circle averages of the planar GFF](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](../gaussian-multiplicative-chaos/kahane-gaussian-multiplicative-chaos-existence.md)
- [Hu–Miller–Peres Hausdorff dimension of thick points of the 2D GFF](hu-miller-peres-gff-thick-points-dimension.md)

## Sources

- J.-P. Kahane, *Sur le chaos multiplicatif*, Ann. Sci. Math. Québec 9 (1985), 105–150.
- N. Berestycki, *An elementary approach to Gaussian multiplicative chaos*, Electron. Commun. Probab. 22 (2017), no. 27, 1–12, [Project Euclid](https://doi.org/10.1214/17-ECP58), Theorem 1.1 and Section 3.
- R. Rhodes and V. Vargas, *Gaussian multiplicative chaos and applications: a review*, Probab. Surv. 11 (2014), 315–392, [Project Euclid](https://doi.org/10.1214/13-PS218), Section 4, Theorem 4.1.
- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge Univ. Press (2025), [Cambridge University Press](https://doi.org/10.1017/9781009405492), Chapter 3.
