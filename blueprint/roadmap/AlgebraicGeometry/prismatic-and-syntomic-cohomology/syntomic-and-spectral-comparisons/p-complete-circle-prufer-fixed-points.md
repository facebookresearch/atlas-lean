# p-complete circle and Prüfer homotopy fixed points

For a prime $p$ and any p-complete spectrum $X$ with continuous circle action, restriction along the discrete $C_{p^\infty}\subset\mathbb T$ gives $X^{h\mathbb T}\simeq X^{hC_{p^\infty}}$.

## Proof sketch

For $f:BC_{p^\infty}\to B\mathbb T$, the right Kan extension of $f^*X$ at a point $b$ of $B\mathbb T$ is the limit over the homotopy fiber $F_b$ of $f$. The paths to $b$ identify the coefficient on this fiber with the constant spectrum $X_b$. The unit at $b$ is therefore induced by $\Sigma^\infty_+F_b\to\mathbb S$. This is a mod-$p$ equivalence, and $X_b$ is $p$-complete, so the unit is an equivalence. Taking limits over $B\mathbb T$ gives the restriction equivalence.

## Depends on

- [The category of spectra](../../../Topology/algebraic-topology/stable-homotopy-theory/spectra.md)
- [p-complete objects in a stable category](../../../Topology/algebraic-topology/stable-homotopy-theory/stable-structure/stable-limits-and-exactness/p-complete-stable-category.md)

## Proof depends on

- [Mod-p-acyclic fibers of the Prüfer-to-circle classifying map](../../../Topology/algebraic-topology/stable-homotopy-theory/spectral-structures-and-cohomology/topological-cyclic-homology/completion-and-fixed-point-comparisons/prufer-circle-classifying-map-mod-p-equivalence.md)
- [Pointwise right Kan extension](../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/pointwise-right-kan-extension.md)

## Sources

- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), proof of Lemma II.4.2, p. 262, and discussion after diagram (1), p. 266.
- Jacob Lurie, *Higher Algebra*, September 2017 — [text](https://www.math.ias.edu/~lurie/papers/HA.pdf), Proposition 1.1.4.1.
