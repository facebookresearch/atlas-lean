# Prüfer homotopy fixed points as a limit of finite cyclic fixed points

For a prime $p$ and a spectrum $Y$ with action of the discrete Prüfer group $C_{p^\infty}$, restriction induces a natural equivalence

$$Y^{hC_{p^\infty}}\xrightarrow{\ \sim\ }\lim_{n\ge0}Y^{hC_{p^n}},$$

where the transitions are restrictions along $C_{p^n}\subset C_{p^{n+1}}$.

## Proof sketch

In the nerve of the one-object groupoid $BC_{p^\infty}$, a simplex is a finite tuple of group elements. Each tuple lies in one $BC_{p^n}$, and the stages containing it form a tail. Apply the dual of the directed-union colimit comparison to the diagram on the opposite nerves in $\mathrm{Sp}^{\mathrm{op}}$. The resulting limit comparison is restriction from the full diagram to the finite-stage limits.

## Depends on

- [The finite cyclic filtration of the Prüfer group](../../../../../topological-groups/discrete-prufer-groups/prufer-finite-cyclic-filtration.md)
- [Homotopy fixed points of a spectrum with group action](../../../stable-structure/homotopy-groups-and-t-structures/homotopy-fixed-points-of-spectrum.md)
- [Limit in an infinity-category](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)

## Sources

- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409, [published edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), proof of Lemma II.4.2, p. 262, for the restriction-limit identification on the cyclic Tate input.
- Jacob Lurie, *Higher Topos Theory*, Annals of Mathematics Studies 170 (2009), [corrected author edition of 2 August 2012](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), dual of Proposition 4.2.3.4, Remark 4.2.3.9 and Corollary 4.2.3.10, pp. 249–253, for limits over directed unions of indexing simplicial sets.
