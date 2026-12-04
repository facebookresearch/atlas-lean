# Model subobjects are stable under infinitesimal translations

Let $\mathcal E$ be cartesian closed with finite limits, let $k$ be an external
commutative ring, and let $R$ be a commutative $k$-algebra object. For a
formally open subobject $c:U\rightarrowtail R^n$ and $r\geq0$, the map

$$
U\times D_r(n)\longrightarrow R^n,\qquad (u,d)\longmapsto c(u)+d
$$

factors uniquely through $c$. Thus, viewing $U$ as a subobject of $R^n$,
$x\in U$ and $d\in D_r(n)$ imply $x+d\in U$, uniformly in parameters.
No KL or characteristic assumption is required; $D_r(0)=1$.

## Depends on

- [Formally open subobjects](formally-open-subobject.md)
- [Coordinate neighbour relations](coordinate-neighbour-relation.md)

## Proof depends on

- [Model embeddings create the coordinate neighbour relation](model-embeddings-create-neighbours.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, the translation-stability consequence
  immediately following the proof of Lemma I.17.2.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
