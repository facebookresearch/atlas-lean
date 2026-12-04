# Monads of a specified neighbour relation

Let $\mathcal E$ have finite limits, let $S\rightarrowtail M\times M$ be a
specified binary relation, and let $x:T\to M$ be a generalized point.
The **monad of $S$ at $x$** is the pullback of the first projection
$p_1:S\to M$ along $x$:

$$
\mathfrak M_S(x)=T\times_{M,p_1}S\longrightarrow T.
$$

As a subobject of $T\times M$ it is
$\{(t,y)\mid (x(t),y)\in S\}$. For $T=1$ this is the fibre
$\{y\in M\mid (x,y)\in S\}$. When $S=C_{r,n}$ on $R^n$, write
$\mathfrak M_r(x)$; the same notation is used for a formal manifold once its
$r$th neighbour relation has been specified. This is a fibre construction,
not an existence claim for a canonical relation or a trivialization.

## Depends on

- [Coordinate neighbour relations](coordinate-neighbour-relation.md)
- [Finite limits](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/finite-limits.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.6, (6.7) and its monad definition, and
  §I.17, the monad definition following Proposition 17.4. Pullback along an
  arbitrary parameterized point is the same fibre construction in a slice.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
