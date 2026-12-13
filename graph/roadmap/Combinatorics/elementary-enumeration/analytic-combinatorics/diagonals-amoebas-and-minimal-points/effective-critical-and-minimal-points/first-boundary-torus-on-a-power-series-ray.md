# First boundary torus on a ray of an origin power series

Let $A,Q\in\mathbb C[z_1,\ldots,z_n]$ be relatively prime, with $n\ge 1$ and $Q(0)\ne 0$, and let $D\subseteq X=(\mathbb C\setminus\{0\})^n$ be the [domain of convergence](../laurent-domains-and-minimal-points/laurent-convergence-domain.md) of the power-series expansion of $A/Q$ at the origin. Fix $w\in X$ and write $tw=(tw_1,\ldots,tw_n)$ for $t>0$. Then the set $\{t>0: tw\in D\}$ is an open interval $(0,t^*)$ with $0<t^*\le\infty$, and if $t^*<\infty$ then the torus

$$T(t^*w)=\{z\in\mathbb C^n: |z_j|=t^*|w_j| \text{ for } 1\le j\le n\}$$

contains a zero of $Q$. This torus is the [log-modulus fibre](../laurent-domains-and-minimal-points/log-modulus-fibre.md) $T_{\ell(w)+(\log t^*)\mathbf 1}$, where $\ell(z)=(\log|z_1|,\ldots,\log|z_n|)$ is the log-modulus map and $\mathbf 1=(1,\ldots,1)$.

## Depends on

- [Log-modulus fibres](../laurent-domains-and-minimal-points/log-modulus-fibre.md)
- [Domain of absolute convergence of a Laurent series](../laurent-domains-and-minimal-points/laurent-convergence-domain.md)

## Proof depends on

- [Downward closure of a power-series convergence domain](downward-closure-of-power-series-convergence.md)
- [Convergence-boundary fibres meet the singular locus](../laurent-domains-and-minimal-points/boundary-fibres-meet-the-singular-locus.md)
- [The Taylor series at the origin of an analytic function has a Cauchy bound](../../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/has-cauchy-bound-taylor-series.md)
- [A Cauchy bound is a finite weighted ℓ¹ norm at some positive polyradius](../../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/has-cauchy-bound-iff-exists-has-l1-bound.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §2.1, printed p. 35 (power-series domains of convergence are unions of open polydisks centred at the origin); §6.4, the first statement of Proposition 6.33 with its proof, printed pp. 170–171, and the proof of Corollary 6.36 with Figure 6.6, printed pp. 171–172. <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
