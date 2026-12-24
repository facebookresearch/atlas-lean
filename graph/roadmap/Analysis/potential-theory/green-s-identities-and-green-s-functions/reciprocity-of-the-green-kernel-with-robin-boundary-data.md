# Reciprocity of the Green kernel with Dirichlet and Robin boundary parts

Let $\Omega\subset\mathbb R^n$, $n\ge2$, be a bounded domain with smooth boundary. Split $\partial\Omega$ into a Dirichlet part and a Robin part, each a union of connected components of $\partial\Omega$ (either may be empty), and let the Robin coefficient $\alpha$ be a continuous real-valued function on the Robin part (a constant included). Let $E$ be the free-space fundamental solution for $\Delta$. Consider a real Green kernel $G(x,y)$ for $\Delta$ such that, for each interior pole $y$, the correction $G(\cdot,y)-E(\cdot-y)$ is harmonic in $\Omega$ and lies in $C^1(\overline\Omega)$. Every pole uses the same boundary partition and the same coefficient $\alpha$:

$$G(\cdot,y)=0\quad\text{on the Dirichlet part},\qquad \partial_{\nu}G(\cdot,y)-\alpha G(\cdot,y)=0\quad\text{on the Robin part},$$

where $\nu$ points into the domain. Then for every pair of distinct interior points $x,y$,

$$G(x,y)=G(y,x).$$

## Depends on

- [Free-space fundamental solution of the negative Laplacian](free-space-fundamental-solution.md): the singular part for $\Delta$ is the negative of the linked fundamental solution for $-\Delta$; its pole has unit mass.
- [Continuous derivatives up to the boundary](differentiability-up-to-the-boundary.md): the correction $G(\cdot,y)-E(\cdot-y)$ is assumed to lie in $C^1(\overline\Omega)$, so classical boundary traces enter Green’s identity; no existence claim for such a kernel is made.
- [Normal derivative along a defining function](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/normal-deriv.md): use a normalized defining-function gradient for the outward normal and reverse it for the inward unit normal here. The Robin derivative acts on the first kernel variable.

## Proof depends on

- [Green's second identity](second-green-identity.md): apply the identity to the kernels at two distinct poles after removing disjoint balls around them. The outer-boundary pairing vanishes: on the Dirichlet part both values vanish; on the Robin part the two terms contain the same factor $\alpha$ and cancel.
- [Gradient of the free-space fundamental solution](gradient-of-the-free-space-kernel.md): with the outward normal of the punctured domain, the singular part for $\Delta$ has integrated normal derivative $-1$ on its small sphere. The other kernel is smooth there. The term with an undifferentiated singular kernel vanishes as the radius shrinks, so the two sphere terms give opposite evaluations at the two poles.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=272), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §7.3.2, pp. 260–262, correction of the free-space kernel in (7.3.4), (7.3.8), Robin and mixed boundary conditions (7.3.12), (7.3.16)–(7.3.17), and Theorem 7.3.2, (7.3.21), p. 262. Ivrii states symmetry there without proof. The punctured-domain verification uses the local flux computation of §7.2.1, (7.2.5)–(7.2.8), pp. 252–253.
