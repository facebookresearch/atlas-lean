# Mod-p-acyclic fibers of the Prüfer-to-circle classifying map

For a prime $p$, let $f:BC_{p^\infty}\to B\mathbb T$ be induced by $[a]\mapsto e^{2\pi ia}$ from the discrete Prüfer group into the continuous circle. Its homotopy fiber at the base point has type $B\mathbb Z[1/p]$ for the discrete group $\mathbb Z[1/p]$. For every homotopy fiber $F$ of $f$, the augmentation $\Sigma^\infty_+F\to\mathbb S$ is an $\mathbb S/p$-equivalence. Also, $\Sigma^\infty_+ f$ is an $\mathbb S/p$-equivalence.

## Proof sketch

The pullback of the covering homomorphism $\mathbb R\to\mathbb T$ along $C_{p^\infty}\to\mathbb T$ is the discrete group $\mathbb Z[1/p]$. The covering is a fibration, so this is a homotopy pullback of the groups. The homotopy pullback of the classifying spaces is connected since the two source spaces are connected and $B\mathbb T$ is simply connected. Looping preserves this pullback and recovers the group diagram, so $B\mathbb Z[1/p]$ maps equivalently to that pullback. Since $B\mathbb R$ is contractible, this identifies the fiber at the base point. Transport in $B\mathbb T$ identifies the other fibers up to equivalence.

The telescope of $S^1\xrightarrow{p}S^1\xrightarrow{p}\cdots$ is a $K(\mathbb Z[1/p],1)$. Its reduced suspension spectrum is the telescope of multiplication by $p$ on the suspended sphere; multiplication by $p$ is an equivalence on this telescope, so its mod-$p$ cofiber is zero. The fiber augmentation thus becomes an equivalence after smashing with $\mathbb S/p$. The map $f$ is the colimit over $B\mathbb T$ of the fiber augmentations $F_b\to *$. Both $\Sigma^\infty_+$ and smash with $\mathbb S/p$ preserve colimits, giving the equivalence on suspension spectra.

## Depends on

- [The discrete Prüfer p-group](../../../../../topological-groups/discrete-prufer-groups/discrete-prufer-p-group.md)
- [Topological group](../../../../../topological-groups/topological-group.md)
- [Topological classifying bar](../../../../../../CategoryTheory/monads/topological-classifying-and-universal-bars/bbar.md)
- [Homotopy Fiber](../../../../../categorical-topology/compact-open-homotopy-pullbacks/homotopy-fiber.md)
- [Suspension spectra with a disjoint basepoint](../../../spectrum-models-and-adjunctions/unpointed-suspension-spectrum-adjunction.md)
- [p-complete objects in a stable category](../../../stable-structure/stable-limits-and-exactness/p-complete-stable-category.md)

## Proof depends on

- [Finite cyclic subgroups exhaust the Prüfer group](../../../../../topological-groups/discrete-prufer-groups/prufer-finite-cyclic-filtration.md)
- [Colimit in an infinity-category](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)

## Expansion

Construct the map of classifying spaces of the exponential inclusion and identify the connected classifying-space pullback of the universal covering. Identify the actual fiber augmentations and the resulting mod-$p$ equivalence on suspension spectra.

## Sources

- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), proof of Lemma II.4.2, p. 262, and discussion after diagram (1), p. 266.
- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 — [book](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Examples 3F.1–3, pp. 311–312.
- J. Peter May, *A Concise Course in Algebraic Topology*, University of Chicago Press, 1999 — [book](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), Chapter 16, §5, pp. 128–129; Chapter 23, §8, pp. 200–202.
