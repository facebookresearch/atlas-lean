# Monadic second-order logic with one binary relation

The language $\mathrm{MSO}(r)$ has one binary relation symbol $r$, countably many individual variables and countably many set variables. The first-order atoms over $r$ are supplemented by membership atoms $P(x)$, and formulas are formed using Boolean connectives and quantifiers over both kinds of variables. A sentence has no free variable of either kind.

A structure has a nonempty domain $W$ and an arbitrary binary relation $r\subseteq W\times W$. Individual variables range over $W$ and set variables range over all subsets of $W$. For two sentences $\varphi,\psi$, write $\varphi\models\psi$ if every such structure satisfying $\varphi$ satisfies $\psi$. In particular, this is neither consequence on finite structures only nor consequence on trees.

## Depends on

- [Relation symbols of the first-order frame language](../../../modal-logic/standard-translation-of-modal-logic/frame-relations.md)

## Proof depends on

None.

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §5, pp. 745–746 (language, unrestricted structures, and consequence in Theorem 20).
