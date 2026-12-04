# Formally open subobjects

Let $\mathcal E$ be cartesian closed with finite limits, let $k$ be an external
commutative ring, and let $R$ be a commutative $k$-algebra object. For a Weil
algebra $W$ over $k$, put $S_W=\operatorname{Spec}_R(W)$ and let
$b_W:1\to S_W$ be its augmentation point.

A subobject $u:U\rightarrowtail X$ is **formally open (monic formally étale)**
relative to $(k,R)$ if for every $W$ the restriction square

$$
\begin{array}{ccc}
U^{S_W}&\xrightarrow{u^{S_W}}&X^{S_W}\\
\operatorname{ev}_{b_W}\downarrow&&\downarrow\operatorname{ev}_{b_W}\\
U&\xrightarrow{u}&X
\end{array}
$$

is a pullback. This is the monic formally étale condition.
Equivalently, for every parameter object $T$, a map $g:T\times S_W\to X$
whose restriction at $b_W$ factors through $U$ factors uniquely through $u$
on its whole domain. No Kock–Lawvere axiom is part of this predicate.

## Terminology

The [neighbour-stability usage](../open-inclusions-and-manifolds/opens-are-formally-open.md)
of *formally open* for subobjects of a finite-dimensional vector space follows
*Synthetic Geometry of Manifolds*, §§1.4–2.1. See the
[coordinate translation theorem](model-subobjects-are-translation-stable.md) for
its comparison with the monic formally étale condition. This note does not
replace the all-Weil restriction-square predicate above by neighbour stability
or assert an equivalence in an arbitrary ambient object.

## Depends on

- [Formally étale maps](formally-etale-map.md)
- [The infinitesimal object Spec_R(W) of a Weil algebra](../../kock-lawvere-axiom/spectra-of-weil-algebras/spectrum-of-a-weil-algebra.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.17, (17.1) and the parameterized lifting
  criterion, specialized to the augmentation points of Weil spectra.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §§1.4 and 2.1, for the terminology
  *formally open* and its comparison with formally étale inclusions.
  [doi:10.1017/CBO9780511691690](https://doi.org/10.1017/CBO9780511691690).
