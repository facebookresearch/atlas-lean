# Locally connected geometric morphism

A geometric morphism $p:\mathcal E\to\mathcal S$ of elementary toposes is **locally
connected** if its inverse image has an $\mathcal S$-indexed left adjoint.

The indexing here has fibres $\mathcal S/B$ and $\mathcal E/p^*B$ for $B\in\mathcal S$.
The fibre inverse image sends $a:A\to B$ to $p^*a:p^*A\to p^*B$; reindexing along
$f:B'\to B$ is pullback along $f$ and $p^*f$, respectively. The inverse image's
reindexing isomorphisms come from its preservation of pullbacks. The left adjunction must
be indexed, with vertical units and counits, not merely an ordinary left adjunction.
Under the canonical identifications of the fibres over $1$ with the original toposes,
write $p_!$ for its underlying left adjoint.

## Depends on

- [Geometric morphism](geometric-morphism.md)
- [Indexed category](../../../fibered-categories-and-descent/indexed-categories/indexed-category.md)
- [Indexed functor](../../../fibered-categories-and-descent/indexed-categories/indexed-functor.md)
- [Indexed adjunction](../../../fibered-categories-and-descent/indexed-categories/indexed-adjunction.md)
- [Indexed slice adjunction](../../../fibered-categories-and-descent/indexed-categories/slice-indexed-adjunction.md)

## Proof depends on

## Related results

- [Locally connected morphisms are essential](locally-connected-morphisms-are-essential.md)
- [Connectedness in the locally connected case](connectedness-criterion-for-locally-connected-morphisms.md)
- [Inverse images preserve indexed products](locally-connected-inverse-image-preserves-indexed-products.md)
- [Inverse images are cartesian closed](locally-connected-inverse-image-is-cartesian-closed.md)

## Sources

- P. T. Johnstone, *Remarks on punctual local connectedness*, TAC 25 (2011), 51–63,
  §1, opening paragraph, p. 52, citing *Sketches of an Elephant*, C3.3.1.
  [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
- B. Jacobs, *Categorical Logic and Type Theory*, North-Holland, 1999,
  Lemma 1.7.5 for inverse-image functors on codomain fibrations and Definition 1.8.6
  for indexed adjunctions. [Book](https://www.cs.ru.nl/B.Jacobs/CLT/bookinfo.html).
