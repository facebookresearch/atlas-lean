# Cyclic orbit sets carry canonical ordered fibers

The functor $V:\Lambda\to\mathrm{Fin}$ sending an periodic ordered integer translation set $T$ to $T/\mathbb Z$ refines canonically to

$$
V:\Lambda\longrightarrow\mathrm{Ass}^{\otimes}_{\mathrm{act}}.
$$

For a cyclic morphism represented by $f:S\to T$ and an orbit $t\in T/\mathbb Z$, choose a lift $\tilde t\in T$ and order the fiber by the ordered set $f^{-1}(\tilde t)$. This ordering is independent of the lift and representative. Composing $V$ with the cut-adjoint self-duality gives $V^\vee:\Lambda^{\mathrm{op}}\to\mathrm{Ass}^{\otimes}_{\mathrm{act}}$, the operator functor for the associative cyclic bar.

## Proof sketch

Changing a lift or representative translates the ordered inverse image by an integer, which preserves its ordering. Monotonicity ensures that the fibers of a composite are ordered by the lexicographic concatenation prescribed in the operator category. This proves functoriality and compatibility with the underlying finite orbit sets.

## Depends on

- [Cyclic categories with a specified translation period](cyclic-period-quotient-category.md)
- [Cut adjoints give the paracyclic self-duality](paracyclic-self-duality.md)
- [The ordered-fiber associative operator category](../../../../../../CategoryTheory/monoidal-categories/higher-algebra/infinity-operads/associative-operator-models/ordered-fiber-associative-operad.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked published PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), PropositionB.1 and its complete ordered-fiber proof, printed pp381–382.
