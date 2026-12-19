# Smoothness of the torsion Picard functor of an abelian scheme

Let $A \to S$ be an abelian scheme over a scheme $S$, with zero section $e$. For each $S$-scheme $T$, the torsion subfunctor $\mathcal{P}ic^\tau_{A/S}$ of the relative Picard functor $\mathcal{P}ic_{A/S}$ consists of isomorphism classes of line bundles $\mathcal{L}$ on $A \times_S T$ rigidified along the base change $e_T \colon T \to A \times_S T$ of $e$, meaning they are equipped with an isomorphism $\mathcal{O}_T \xrightarrow{\sim} e_T^*\mathcal{L}$. On each geometric fibre of $A \times_S T \to T$, the class of some positive tensor power of the restricted line bundle must lie in the identity component of that fibre’s Picard scheme.

**Theorem.** The functor $\mathcal{P}ic^\tau_{A/S}$ is represented by an open algebraic subspace of the algebraic space representing $\mathcal{P}ic_{A/S}$. This open subspace is smooth over $S$.

For formal smoothness, let $T_0 \hookrightarrow T$ be a square-zero closed immersion of affine $S$-schemes. The lifting problem is to extend a line bundle representing a class in $\mathcal{P}ic^\tau_{A/S}(T_0)$ from $A \times_S T_0$ to $A \times_S T$. The group law on $A$ forces the obstruction to extending the line bundle to vanish.

## Depends on

- [Abelian scheme](abelian-scheme.md)
- [Representability of relative Picard functors](../rigidity-line-bundles-and-duality/picard-representability-and-cohomology-bounds-for-duality.md)

## Sources

- D. Robert, *Theory of abelian varieties and their moduli spaces*, draft dated 7 March 2023, <https://www.math.u-bordeaux.fr/~damienrobert/pro/publications/books/avtheory.pdf>: §2.3.2, p. 13 (rigidification); Theorem 2.3.4(i) and Remark 2.3.6, p. 14 (representability and the open torsion subfunctor); proof of Theorem 2.3.7, p. 15 (application to abelian schemes, citing Mumford, *Geometric Invariant Theory*, Proposition 6.7, for smoothness and the obstruction argument).
