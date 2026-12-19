# Radial torus test for power-series minimality

Let $A,Q\in\mathbb C[z_1,\ldots,z_n]$ be relatively prime, with $n\ge 1$ and $Q(0)\ne 0$, and consider the power-series expansion of $A/Q$ at the origin, with [domain of convergence](../laurent-domains-and-minimal-points/laurent-convergence-domain.md) $D\subseteq X=(\mathbb C\setminus\{0\})^n$. Let $w\in X$ with $Q(w)=0$. Then $w$ is [minimal](../laurent-domains-and-minimal-points/minimal-point-of-a-laurent-expansion.md) for this expansion, that is $w\in\partial_X D$, if and only if for every $t$ with $0<t<1$ the torus

$$T(tw)=\{z\in\mathbb C^n: |z_j|=t|w_j| \text{ for } 1\le j\le n\}$$

contains no zero of $Q$. Each such torus is the [log-modulus fibre](../laurent-domains-and-minimal-points/log-modulus-fibre.md) $T_{\ell(w)+(\log t)\mathbf 1}$, where $\ell(z)=(\log|z_1|,\ldots,\log|z_n|)$ is the log-modulus map and $\mathbf 1=(1,\ldots,1)$.

## Depends on

- [Minimal points of a Laurent expansion](../laurent-domains-and-minimal-points/minimal-point-of-a-laurent-expansion.md)
- [Log-modulus fibres](../laurent-domains-and-minimal-points/log-modulus-fibre.md)
- [Domain of absolute convergence of a Laurent series](../laurent-domains-and-minimal-points/laurent-convergence-domain.md)

## Proof depends on

- [Downward closure of a power-series convergence domain](downward-closure-of-power-series-convergence.md)
- [First boundary torus on a ray of an origin power series](first-boundary-torus-on-a-power-series-ray.md)
- [Logarithmic convexity of Laurent convergence](../laurent-domains-and-minimal-points/log-convex-laurent-convergence.md)
- [Nonremovable singularities of a reduced rational function](../laurent-domains-and-minimal-points/singular-locus-of-reduced-rational-function.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §6.4, Proposition 6.33, printed pp. 170–171, and Corollary 6.36 (the power-series statement) with its proof, printed pp. 171–172; §8.3, condition (8.5), printed p. 253. <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
