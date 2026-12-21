# Uniform control of the diagonal tails in the Bergman kernel expansion

Let $U\subseteq\mathbb C^n$ be a domain and let $(\varphi_j)_{j\in I}$ be a complete orthonormal system in its volume Bergman space $A^2(U)$, the holomorphic functions square-integrable for ordinary volume. Write $D(z)=K_U(z,\bar z)$ for the diagonal of its reproducing kernel. Suppose we have the continuous function $D$ and the pointwise diagonal identity

$$D(z)=\sum_{j\in I}|\varphi_j(z)|^2.$$

For every compact $L\subset U$ and $\varepsilon>0$, one finite set $F\subset I$ suffices throughout $L$:

$$0\le D(z)-\sum_{j\in F}|\varphi_j(z)|^2<\varepsilon\qquad(z\in L).$$

No ordering of the basis is needed.

## Depends on

- [The volume Bergman space of a domain in several variables](../../analytic-function-spaces/bergman-kernels-on-complex-domains/square-integrable-holomorphic-functions.md)
- [The volume Bergman kernel and the conjugate domain](../../analytic-function-spaces/bergman-kernels-on-complex-domains/kernel-convention.md)
- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md): orthonormality is for the volume inner product, and completeness of the system means its linear span is dense.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the basis functions are holomorphic, hence continuous in the domain.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): the estimate concerns interior compact sets, not the boundary of the domain.

## Proof depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): for finite $F$, set $R_F=D-\sum_{j\in F}|\varphi_j|^2$. It is continuous and nonnegative by the hypotheses. The relatively open sets $\{z\in L:R_F(z)<\varepsilon\}$ cover $L$: the sum of nonnegative terms is the supremum of its finite subsums.
- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md): take a finite subcover and let $F$ be the union of its index sets. Adding indices decreases the remainder, so $R_F<\varepsilon$ everywhere on $L$. This holds also for every larger finite index set.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=164), v4.5 (December 9, 2026), §5.2, Proposition 5.2.5, printed p. 163: its uniform convergence of the kernel expansion on compact sets, applied to the compact set of pairs $(z,\bar z)$ with $z\in L$, gives the display. Its proof, printed pp. 163–164, gives the pointwise diagonal identity on p. 164; the continuity of the diagonal follows from the joint holomorphy stated after Proposition 5.2.2 on p. 162.
- Pinned Mathlib: [Dini’s compact-set theorem for an increasing family of continuous functions with continuous pointwise limit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/Dini.lean#L94-L102), applied to the finite diagonal sums ordered by inclusion.
