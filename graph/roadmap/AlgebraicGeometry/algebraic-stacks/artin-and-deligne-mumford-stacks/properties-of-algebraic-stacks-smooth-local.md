# Smooth-local properties of algebraic stacks

Any property $\mathcal{P}$ of schemes that is local in the smooth topology transfers unambiguously to algebraic stacks: an algebraic stack $\mathcal{X}$ has property $\mathcal{P}$ on one smooth surjective scheme atlas $U \to \mathcal{X}$ if and only if every smooth morphism $V \to \mathcal{X}$ from a scheme has property $\mathcal{P}$.

Let $\mathcal{P}$ be a property of schemes that is **local in the smooth topology**: whenever $f \colon U \to V$ is a smooth morphism of schemes, $\mathcal{P}(V)$ implies $\mathcal{P}(U)$, and whenever $\{f_i \colon U_i \to V\}_{i \in I}$ is a smooth covering, $\mathcal{P}(U_i)$ for all $i$ implies $\mathcal{P}(V)$. Examples include being reduced, locally Noetherian, normal, regular, and Cohen–Macaulay.

**Lemma.** Let $\mathcal{X}$ be an algebraic stack over $S$ and let $\mathcal{P}$ be a property of schemes that is local in the smooth topology. The following conditions are equivalent:

1. there exists a scheme $U$ and a surjective smooth morphism $U \to \mathcal{X}$ such that $U$ has property $\mathcal{P}$;
2. for every scheme $V$ and every smooth morphism $V \to \mathcal{X}$, the scheme $V$ has property $\mathcal{P}$.

If $\mathcal{X}$ is representable by a scheme $X$, these conditions are equivalent to $X$ having property $\mathcal{P}$.

## Depends on

- [Two-fiber products of algebraic stacks and lifting morphisms to presentations](two-fiber-products-of-algebraic-stacks.md)
- [Smooth Atlas](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/smooth-atlas.md)

## Proof depends on

- [Two-fiber products of algebraic stacks and lifting morphisms to presentations](two-fiber-products-of-algebraic-stacks.md)
- [Smooth groupoid presentation of an algebraic stack](smooth-groupoid-presentation-of-an-algebraic-stack.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 04YF](https://stacks.math.columbia.edu/tag/04YF)) and Definition ([Tag 04YG](https://stacks.math.columbia.edu/tag/04YG)).
- G. Laumon and L. Moret-Bailly, [*Champs algébriques*](https://doi.org/10.1007/978-3-540-24899-6), Ergebnisse der Math. 39, Springer, 2000, §4.14.
