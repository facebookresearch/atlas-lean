# Ideal decalage is filtered connective truncation

Let $I\subset R$ be an effective Cartier ideal and $K\in D(R)$. The underlying complex of $\tau_B^{\le0}(I^\bullet\otimes_R K)$ is naturally $L\eta_I K$. Here the filtration has term $I^i\otimes_R K$ at index $i$, and the underlying complex is the colimit as $i\to-\infty$, not an adic completion. A filtered map from a Beilinson-connective filtration to $I^\bullet\otimes_R K$ therefore factors through the connective cover at the filtered level and gives a map to $L\eta_I K$ on underlying complexes.

## Proof sketch

Use termwise $I$-torsion-free cochains and filter $\eta_I K^\bullet$ by $G^i=I^iK^\bullet\cap\eta_I K^\bullet$ inside $K^\bullet[1/I]$. The inclusion $G^\bullet\to I^\bullet K^\bullet$ induces the good truncation through degree $i$ on $\operatorname{gr}^i$: the graded inclusion is an isomorphism below $i$, is zero above $i$, and has image the cocycles in degree $i$. At the inverse-limit term as $i\to+\infty$, the inclusion is an equivalence: in degree $n$ it is an isomorphism for $i>n$. The graded and inverse-limit tests identify the connective-cover map; taking the colimit as $i\to-\infty$ recovers $\eta_I K^\bullet$. Apply the right adjoint defining the cover to get the stated factorization.

## Depends on

- [The derived category of an abelian category](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md)
- [Cartier ideals](../../../RingTheory/not-yet-classified/bounded-prisms/is-cartier-ideal.md)
- [The Beilinson t-structure on filtered complexes](beilinson-filtered-t-structure.md)
- [The ideal decalage cochain functor](decalage-ideal-cochain-functor.md)
- [Colimits in infinity-categories](../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)

## Proof depends on

- [Good truncation of cochain complexes](../../not-yet-classified/syntomic-nearby-comparisons/good-truncation-bridge.md)
- [Adjunctions of infinity-categories](../../../CategoryTheory/higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/infinity-adjunction.md)
- [Limits in infinity-categories](../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)
- [The cofiber square in a stable infinity-category](../../../Topology/not-yet-classified/stable-infinity-finite-diagrams/is-pushout-square.md)

## Sources

- B. Bhatt, M. Morrow and P. Scholze, *Topological Hochschild homology and integral $p$-adic Hodge theory*, Publ. Math. IHÉS **129** (2019), 199–310 — [published edition](https://www.numdam.org/item/10.1007/s10240-019-00106-9.pdf), Theorem 5.4(2) and Proposition 5.8 and its proof, pp. 238–239; the colimit convention is in §5.1.
