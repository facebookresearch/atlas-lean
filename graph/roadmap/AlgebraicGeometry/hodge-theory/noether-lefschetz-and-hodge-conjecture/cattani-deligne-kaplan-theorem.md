# Cattani–Deligne–Kaplan theorem on algebraicity of Hodge loci

For any polarized variation of integral Hodge structure of even weight $2p$ over a smooth quasi-projective complex algebraic variety $S$, every irreducible component of the Hodge locus is a closed algebraic subvariety of $S$.

Let $S$ be a smooth connected quasi-projective complex algebraic variety, and let $(\mathbb{V}_{\mathbb{Z}}, \mathcal{F}^\bullet, Q)$ be a polarized variation of integral Hodge structure of even weight $2p$ ($p \ge 0$) on $S$. On any fiber $s \in S$, the Weil operator $C$ acts as $i^{p-p} = 1$ on $\mathcal{H}^{p,p}_s$, so every non-torsion Hodge class $\lambda \in \mathbb{V}_{\mathbb{Z}, s} \cap \mathcal{F}^p \mathcal{V}_s$ has strictly positive Hodge norm squared $Q(C\lambda, \lambda) = Q(\lambda, \lambda) > 0$. For any real bound $K > 0$, define the bounded-norm Hodge locus

$$\mathrm{HL}(\mathbb{V}, K) = \bigl\{s \in S : \exists\, \lambda \in \mathbb{V}_{\mathbb{Z}, s} \cap \mathcal{F}^p \mathcal{V}_s \text{ with } 0 < Q(\lambda, \lambda) \le K\bigr\}.$$

**Theorem (Cattani–Deligne–Kaplan 1995, Theorem 1.1).**

1. For every $K > 0$, $\mathrm{HL}(\mathbb{V}, K)$ is a closed algebraic subvariety of $S$ (with finitely many irreducible components).
2. In particular, every local analytic branch $S_\lambda$ of the Hodge locus $\mathrm{HL}(\mathbb{V})$ extends to a closed algebraic subvariety of $S$; the total Hodge locus $\mathrm{HL}(\mathbb{V})$ is a countable union of closed algebraic subvarieties of $S$.

## Expansion

The planned route goes through the space of pairs of a point and a Hodge class of bounded squared norm. That this space is algebraic and finite over $S$ is a goal with [its own page](algebraicity-of-the-space-of-hodge-classes-of-bounded-norm.md); its exact form has to be compared with the article first. If it holds in the form given there, the two items above follow:

- $\mathrm{HL}(\mathbb V,K)$ is the image of the pairs with a nonzero class, and a finite morphism is closed;
- each irreducible component of the germ of $S_\lambda$ at $s$ is an irreducible component of the germ at $s$ of the image of an irreducible component through $(s,\lambda)$. The germ of the image can have further components.

A source check compares the two items with the corollaries in the cited article and book.

## Depends on

- [Hodge locus of a variation of Hodge structure](hodge-locus-of-a-variation-of-hodge-structure.md)
- [Polarized variation of Hodge structure](../variations-of-hodge-structure/variation-of-hodge-structure.md)

## Proof depends on

- [The space of Hodge classes of bounded norm is analytic and finite over the base](space-of-hodge-classes-of-bounded-norm.md)
- [Algebraicity of the space of Hodge classes of bounded norm](algebraicity-of-the-space-of-hodge-classes-of-bounded-norm.md), a goal whose form is provisional
- [Finite morphisms are the proper locally quasi-finite morphisms](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/zariski-s-main-theorem/finite-iff-proper-and-locally-quasi-finite.md), as a proper morphism is closed
- [Local dimension, dimension and pure dimension of an analytic set](../../../Analysis/complex-analysis/several-complex-variables/zero-sets-of-holomorphic-functions/regular-points-and-dimension/dimension-and-pure-dimension.md)

- An irreducible complex algebraic variety is connected in the analytic topology, and a nonempty Zariski open subset of it is dense in this topology (Shafarevich's book, cited below)

## Sources

- E. Cattani, P. Deligne, and A. Kaplan, *On the locus of Hodge classes*, [J. Amer. Math. Soc. 8 (1995), 483–506](https://doi.org/10.1090/S0894-0347-1995-1273413-2), Theorem 1.1 and Theorem 1.3.
- B. Bakker, B. Klingler, and J. Tsimerman, *Tame topology of arithmetic quotients and algebraicity of Hodge loci*, [J. Amer. Math. Soc. 33 (2020), 917–939](https://doi.org/10.1090/jams/952), Theorem 1.4.
- J. Carlson, S. Müller-Stach, and C. Peters, [*Period Mappings and Period Domains*](https://doi.org/10.1017/9781316995846), 2nd ed., Cambridge University Press, 2017, §15.3, Theorem 15.3.1.
- I. R. Shafarevich, *Basic Algebraic Geometry 2*, 3rd ed., Springer, 2013, Chapter 7, Sections 1 and 2, [doi:10.1007/978-3-642-38010-5](https://doi.org/10.1007/978-3-642-38010-5), for the analytic topology of complex algebraic varieties.
