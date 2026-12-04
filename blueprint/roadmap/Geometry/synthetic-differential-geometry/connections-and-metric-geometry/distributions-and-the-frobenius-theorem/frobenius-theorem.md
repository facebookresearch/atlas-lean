# The Frobenius theorem

Work in an arbitrary ringed topos $(\mathcal E,R)$, with $R$ a commutative $\mathbb Q$-algebra
object satisfying the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. A manifold is given locally by
formally open charts in finite-free $R$-modules, using the specified openness and cover notion.
Write $x\sim_k y$ for the $k$th neighbour relation and $M_k(x)$ for its monad; $\sim$ and $M(x)$
mean first order. No particular smooth model is chosen.

Use the chosen openness and connectedness notions of the ringed topos,
and assume that $R$ and its linear monads are connected as in the source.
Let $\approx$ be an involutive $k$-dimensional distribution on $M$.

A **leaf through $x$** is a connected integral subobject $Q(x)$ containing
$x$ such that every connected integral subobject $F$ containing $x$ satisfies
$F\subseteq Q(x)$. This is a greatest-subobject condition, not merely a
maximal element of an inclusion order.

Kock's **Frobenius integrability postulate** asserts that such a leaf exists
through every point. The source takes this existence assertion as an
additional integration axiom; it is not proved from KL or microlinearity.

Given a leaf through each point, the following are consequences rather than
additional postulates: each leaf is unique, $y\in Q(x)$ implies
$Q(y)=Q(x)$, the leaves partition $M$, and

$$
M_1(x)\cap Q(x)=M_\approx(x).
$$

The last equality uses connectedness of the linear submonad
$M_\approx(x)$. This page separates the postulated existence assertion from
these uniqueness, partition and monad-intersection results.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [Geometric distributions](geometric-distribution.md) — `af_7a5b97a436a9391099242c25`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §2.6, Definition 2.6.3, Propositions 2.6.4–2.6.5 and Theorem 2.6.10
  (explicitly postulated); §9.6 for connectedness. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
