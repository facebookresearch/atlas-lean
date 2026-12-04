# Microlinear object

Let $k$ be a commutative ring in $\mathbf{Set}$, let $\mathcal E$ be a cartesian
closed category with finite limits, and let $R$ be a commutative $k$-algebra object.
The external scalar structure is a unital ring map
$k\to\operatorname{Hom}_{\mathcal E}(1,R)$.
For a Weil algebra $W$ over $k$, write $\operatorname{Spec}_R(W)$ for its
infinitesimal spectrum. The Weil algebras have the specified coordinates of I.16:
$W=k^N$, $N\geq1$, with unit $(1,0,\ldots,0)$, augmentation the first projection,
and augmentation ideal $I$ satisfying $I^N=0$.

An object $M$ is **microlinear**, relative to $(k,R)$, if it perceives as a colimit
every cocone obtained by applying the contravariant functor
$\operatorname{Spec}_R$ to a finite limit cone of commutative $k$-algebras all of
whose vertices, including the limit vertex, are isomorphic to Weil algebras.
Precisely, for every such cone $W\to W_j$, the canonical map

$$
M^{\operatorname{Spec}_R(W)}\longrightarrow
\lim_j M^{\operatorname{Spec}_R(W_j)}
$$

is an isomorphism. The limit is taken in commutative $k$-algebras, not merely in a
subcategory with a different notion of limit. This condition includes arbitrary
parameters, not just global points.

## Depends on

- [An object perceiving a cocone as a colimit](perceived-colimits.md)
- [The infinitesimal object Spec_R(W) of a Weil algebra](../../kock-lawvere-axiom/spectra-of-weil-algebras/spectrum-of-a-weil-algebra.md)

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, Appendix D, definition
  after (D.1) and its example of a Weil-algebra pullback; §I.16 for the external
  base ring, Weil algebras and relative spectra.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
