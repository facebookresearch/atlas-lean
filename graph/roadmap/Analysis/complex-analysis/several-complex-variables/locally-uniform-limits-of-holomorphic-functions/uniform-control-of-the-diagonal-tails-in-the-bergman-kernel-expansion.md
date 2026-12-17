# Uniform control of the diagonal tails in the Bergman kernel expansion

Let $U\subseteq\mathbb C^n$ be a domain and let $(\varphi_j)_{j\in I}$ be a complete orthonormal system in its volume Bergman space $A^2(U)$, the holomorphic functions square-integrable for ordinary volume. Write $D(z)=K_U(z,\bar z)$ for the diagonal of its reproducing kernel. Suppose we have the continuous function $D$ and the pointwise diagonal identity

$$D(z)=\sum_{j\in I}|\varphi_j(z)|^2.$$

For every compact $L\subset U$ and $\varepsilon>0$, one finite set $F\subset I$ suffices throughout $L$:

$$0\le D(z)-\sum_{j\in F}|\varphi_j(z)|^2<\varepsilon\qquad(z\in L).$$

In particular, for any finite $H\subset I\setminus F$ and $z,w\in L$, the sum $\sum_{j\in H}|\varphi_j(z)\overline{\varphi_j(w)}|$ is less than $\varepsilon$. No ordering of the basis is needed. A bound on $D$ alone is not a bound tending to zero for these tails.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md): orthonormality is for the volume inner product, and completeness of the system means its linear span is dense.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the basis functions are holomorphic, hence continuous in the domain.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): the estimate concerns interior compact sets, not the boundary of the domain.

## Proof depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): for finite $F$, set $R_F=D-\sum_{j\in F}|\varphi_j|^2$. It is continuous and nonnegative by the hypotheses. The relatively open sets $\{z\in L:R_F(z)<\varepsilon\}$ cover $L$: the sum of nonnegative terms is the supremum of its finite subsums.
- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md): take a finite subcover and let $F$ be the union of its index sets. Adding indices decreases the remainder, so $R_F<\varepsilon$ everywhere on $L$. This holds also for every larger finite index set.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): apply the finite-vector inequality to $(|\varphi_j(z)|)_{j\in H}$ and $(|\varphi_j(w)|)_{j\in H}$. Their squared norms are bounded by $R_F(z)$ and $R_F(w)$ respectively. The product of their norms is therefore less than $\varepsilon$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=164), v4.5 (December 9, 2026), §5.2, Proposition 5.2.5 and proof, printed pp. 163–164; the continuity of the diagonal follows from the joint holomorphy stated after Proposition 5.2.2 on p. 162. Page 164 gives the pointwise diagonal identity and applies Cauchy–Schwarz to the full sums. The finite-subcover argument above supplies the uniform tail step; it is not printed there.
- Pinned Mathlib: [Dini’s compact-set theorem for an increasing family of continuous functions with continuous pointwise limit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/Dini.lean#L94-L102), applied to the finite diagonal sums ordered by inclusion.
