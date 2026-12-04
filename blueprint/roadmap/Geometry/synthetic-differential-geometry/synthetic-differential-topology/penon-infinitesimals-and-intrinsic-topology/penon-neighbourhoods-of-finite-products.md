# Penon neighbourhoods commute with finite products

Let $\mathcal E$ be an elementary topos, let $I$ be a finite external set,
let $X_i$ be objects and let $x_i:T\to X_i$ be generalized points with a
common parameter object $T$. Put $X=\prod_iX_i$ and $x=(x_i)_i:T\to X$.
As subobjects of $T\times X$,

$$
\{(t,y)\mid\neg\neg(y=x(t))\}
=
\{(t,y)\mid\bigwedge_{i\in I}\neg\neg(y_i=x_i(t))\}.
$$

Equivalently, the Penon neighbourhood family of $x$ is the fibre product
(over $T$) of the neighbourhood families of the $x_i$. For $I$ empty,
$X=1$ and the family is $T\to T$. In particular, for a ring object $R$
and $n\geq0$,

$$
\Delta_{R^n}(0)=\Delta_R(0)^n.
$$

No KL or field axiom is required; this is a finite-product statement,
not an assertion about infinite products.

## Proof sketch

Equality in a finite product is the conjunction of the coordinate
equalities. The double-negation Lawvere–Tierney topology preserves truth
and binary meets, hence finite conjunctions. Apply this to those equality
subobjects, using pullback naturality of the Heyting operations.

## Depends on

- [Penon infinitesimals](penon-infinitesimals.md)
- [Elementary topos](../../../../CategoryTheory/topos-theory/elementary-toposes/is-topos.md)

## Proof depends on

- [Double negation is a Lawvere–Tierney topology](../../../../CategoryTheory/topos-theory/internal-logic/geometric-theories-and-topologies/double-negation-topology.md)
- [Subobject lattices in a topos are Heyting algebras](../../../../CategoryTheory/topos-theory/internal-logic/generalized-elements-and-satisfaction/heyting-algebra-of-subobjects.md)

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992,
  §V.1, the Lawvere–Tierney topology axioms (a) and (c) and the double-negation
  example after Theorem 2; §VI.1, Theorem 3; §IV.8, Theorem 1 for pullback
  naturality of the Heyting operations. These yield the displayed
  finite-conjunction calculation.
  [doi:10.1007/978-1-4612-0927-0](https://doi.org/10.1007/978-1-4612-0927-0).
- A. Kock, *Synthetic Differential Geometry*, 2nd ed., Cambridge University
  Press, 2006, §III.10, (10.6), for the coordinate finite-conjunction form
  of the double-negation neighbourhood.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
