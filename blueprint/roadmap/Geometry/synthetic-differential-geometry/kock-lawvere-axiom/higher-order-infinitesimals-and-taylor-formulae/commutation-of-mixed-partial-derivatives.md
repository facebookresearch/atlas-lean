# Mixed partial derivatives commute where both are defined

Let $\mathcal E$ be cartesian closed with finite limits, let $R$ be a commutative ring object
satisfying Axiom 1, and let $f:U\to R$ with $U\hookrightarrow R^n$ a subobject. Define partial
derivatives on their natural infinitesimal-translation domains.

For $1\leq i,j\leq n$, let $U_{ij}$ be the domain of $\partial_i(\partial_j f)$ and let
$U_{ji}$ be the domain of $\partial_j(\partial_i f)$. On their intersection as subobjects of
$R^n$, the two morphisms agree:

$$
\partial_i\partial_j f=\partial_j\partial_i f.
$$

This asserts equality only where both iterated partial derivatives are defined, not an extension
to all of $U$. For $U=R^n$ every iterated partial is defined on the whole coordinate object.
All equalities are uniform in generalized elements and parameters. No factorial or
$\mathbb Q$-algebra hypothesis is needed.

The coefficient of $d_1d_2$ in the unique expansion on $D\times D$, obtained by two applications
of Axiom 1, computes either order of differentiation.

## Depends on

- [Derivative and partial derivatives](../the-kock-lawvere-axiom/derivative.md)
- [The Kock–Lawvere axiom](../the-kock-lawvere-axiom/kock-lawvere-axiom.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.4, Proposition 4.2 and the preceding argument using
  Proposition 4.1 and (4.4).
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
