# Cut adjoints give the paracyclic self-duality

For a nondecreasing integer-equivariant map $f:S\to T$ of periodic ordered integer translation sets, set

$$
f^\vee(x)=\min\{y\in S\mid f(y)\ge x\}.
$$

This gives a contravariant equivalence $\Lambda_\infty\simeq\Lambda_\infty^{\mathrm{op}}$. Its inverse on morphisms is the distinct formula

$$
f(y)=\max\{x\in T\mid f^\vee(x)\le y\}.
$$

The equivalence descends to $\Lambda_p\simeq\Lambda_p^{\mathrm{op}}$ for every $p\ge1$. Applying the minimum construction twice is not the displayed inverse.

## Proof sketch

Integer periodicity makes the defining set nonempty and bounded below in the discrete ordered translation set. The relation $f(y)\ge x\iff y\ge f^\vee(x)$ proves monotonicity, integer equivariance, reversed composition, and the maximum reconstruction. Adding an integer $k$ to $f$ subtracts $k$ from $f^\vee$, so the period-$p$ relations descend on both sides.

## Depends on

- [The paracyclic category](paracyclic-category.md)
- [Cyclic categories with a specified translation period](cyclic-period-quotient-category.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked published PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), AppendixB, cut-adjoint equivalence and distinct inverse formula, printed p381; formula visually checked in the published page.
