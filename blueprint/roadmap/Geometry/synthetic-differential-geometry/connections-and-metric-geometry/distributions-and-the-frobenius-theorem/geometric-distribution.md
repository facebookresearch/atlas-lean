# Geometric distributions

Work in an arbitrary ringed topos $(\mathcal E,R)$, with $R$ a commutative $\mathbb Q$-algebra
object satisfying the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. A manifold is given locally by
formally open charts in finite-free $R$-modules, using the specified openness and cover notion.
Write $x\sim_k y$ for the $k$th neighbour relation and $M_k(x)$ for its monad; $\sim$ and $M(x)$
mean first order. No particular smooth model is chosen.

A **pre-distribution** is a reflexive symmetric subrelation $\approx$ of
first neighbours. It is involutive if

$$
x\approx y\ \land\ x\approx z\ \land\ y\sim z\ \Longrightarrow\ y\approx z.
$$

It is a $k$-dimensional distribution when each
$M_\approx(x)\subseteq M(x)$ is, in a centred chart $M(x)\cong D(V)$,
of the form $D(U)$ for a rank-$k$ finite-free complemented submodule $U\subseteq V$.
An integral subobject $F$ satisfies $x,y\in F$ and $x\sim y\Rightarrow x\approx y$.
Involutivity is equivalent to every $M_\approx(x)$ being integral.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [The neighbour relations of a vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/neighbour-relation.md) — `af_e42b0d3973db041be85533a2`
- [Infinitesimal spaces of a finite-dimensional vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/infinitesimal-spaces-of-a-vector-space.md) — `af_ad89aaff952577cbb4fc0989`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §1.1, complemented finite-dimensional subspaces; §2.6, Definitions 2.6.1
  and 2.6.6, Proposition 2.6.2 and the distribution definition. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
