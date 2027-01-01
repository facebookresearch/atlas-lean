# Torus symmetrization of continuous plurisubharmonic exhaustions

Let $n\ge 1$ and let $U\subseteq\mathbb C^n$ be a Reinhardt domain, not necessarily complete. Write $T=\{\lambda\in\mathbb C^n:|\lambda_j|=1\text{ for all }j\}$ and $\lambda z=(\lambda_j z_j)_{j=1}^n$.

For every continuous plurisubharmonic function $u:U\to\mathbb R$, the orbit maximum

$$
M(z)=\max_{\lambda\in T}u(\lambda z)
$$

is continuous and plurisubharmonic on $U$, and $M(\mu z)=M(z)$ for all $z\in U$ and $\mu\in T$. Here plurisubharmonicity means the submean inequality on every complex line disc whose closure lies in $U$.

If $u$ is an exhaustion, so is $M$: for every real $c$, the closure of $\{z\in U:M(z) < c\}$ in $\mathbb C^n$ is compact and contained in $U$.

## Depends on

- [Complete Reinhardt domain](complete-reinhardt-domain.md): the Reinhardt condition of invariance under coordinate rotations.
- [Is Plurisubharmonic](../../../../../AlgebraicGeometry/arakelov-geometry/adelic-metrics-and-heights/model-metrics-and-local-chern-currents/hermitian-local-chern-models/is-plurisubharmonic.md): continuity and the complex-line submean inequality.
- [Hartogs pseudoconvexity by a continuous exhaustion](hartogs-pseudoconvexity.md): relative compactness of strict sublevels.

## Proof depends on

- [Torus maxima of continuous functions on Reinhardt domains](torus-maxima-of-continuous-functions-on-reinhardt-domains.md)
- [Monotonicity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): comparison of angular means.

## Sources

- The orbit maximum theorem is derived here. For the Reinhardt, complex-line and exhaustion conventions only: [Jiří Lebl, *Tasty Bits of Several Complex Variables*, version 4.5 (2026, §1.2, p. 25; §2.4, Definition 2.4.8, pp. 83–84; §2.5, Definition 2.5.3, p. 92)][lebl2026scv] (not read; unverified).

[lebl2026scv]: https://www.jirka.org/scv/scv.pdf
