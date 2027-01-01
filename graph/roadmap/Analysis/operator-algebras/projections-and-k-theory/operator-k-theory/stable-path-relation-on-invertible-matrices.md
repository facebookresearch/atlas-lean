# Stable invertible matrices and finite-stage paths

Let $C$ be a unital complex C-star algebra. For $n \ge 1$ let $\mathrm{GL}_n(C)$ be the group of the invertible elements of the C-star algebra $M_n(C)$,
with the norm topology. The maps $u \mapsto \operatorname{diag}(u, 1)$ embed $\mathrm{GL}_n(C)$ into $\mathrm{GL}_{n+1}(C)$; the union of the groups along these
embeddings is the group $\mathrm{GL}_\infty(C)$. So $u \in \mathrm{GL}_n(C)$ and its **padding** $\operatorname{diag}(u, 1_{N - n})$, for $N \ge n$, are the same
element of $\mathrm{GL}_\infty(C)$. In terms of the [zero padding](../../matrices-over-c-star-algebras/padding/zero-extend-star-alg-hom.md)
$Z \colon M_n(C) \to M_N(C)$, the padding of $u$ is $1 + Z(u - 1)$.

Two elements of $\mathrm{GL}_\infty(C)$ are **stably path-equivalent**, written $u \approx v$, if for some $N$ both are represented in $\mathrm{GL}_N(C)$ and there is a
norm-continuous path $[0, 1] \to \mathrm{GL}_N(C)$ from $u$ to $v$. The set of all $u$ with $u \approx 1$ is denoted by $\mathrm{GL}_\infty(C)_0$.

Every path lies in one finite stage. No topology on $\mathrm{GL}_\infty(C)$ is used.

## Depends on

- [C*-algebra, not necessarily with an identity element](../../cstar-foundations/cstar-algebra.md)
- [Zero Extend Star Alg Hom](../../matrices-over-c-star-algebras/padding/zero-extend-star-alg-hom.md)

## Related topics

- [Paths in the direct limit topology on stable invertible matrices](paths-in-the-direct-limit-of-invertible-matrices.md): stable
  path-equivalence is joining by a path for that topology.

## Sources

- B. Blackadar, *K-Theory for Operator Algebras*, second edition, 1998, Section 8.1, Definition 8.1.1 (not read; unverified).
