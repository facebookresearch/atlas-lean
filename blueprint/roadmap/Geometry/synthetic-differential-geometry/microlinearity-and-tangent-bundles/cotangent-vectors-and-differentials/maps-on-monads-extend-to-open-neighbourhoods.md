# Maps on monads extend to open neighbourhoods

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds.
Let $M$ be a manifold, $x\in M$ and $k\geq1$.

1. Every map $j:\mathfrak M_k(x)\to N$ into a manifold $N$ extends to a map $J:U\to N$ on an open
   subobject $U\subseteq M$ containing $x$. Consequently $j$ maps $\mathfrak M_k(x)$ into
   $\mathfrak M_k(j(x))$, and for $k=1$ it preserves the affine combinations $(1-t)\cdot x+t\cdot x'$ with
   $t\in R$ and $x'\in\mathfrak M(x)$: $j((1-t)\cdot x+t\cdot x')=(1-t)\cdot j(x)+t\cdot j(x')$.
2. Likewise, every map $j:\mathfrak M_k(x)\to W$ into a Kock–Lawvere vector space $W$ extends to a map
   $U\to W$ on an open subobject $U\ni x$, and for $k=1$ it preserves the same affine combinations.

## Depends on

- [Manifolds](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)
- [The neighbour relations of a manifold](../../synthetic-differential-topology/open-inclusions-and-manifolds/neighbour-relations-of-a-manifold.md)
- [Étaleness notions and open inclusions](../../synthetic-differential-topology/open-inclusions-and-manifolds/etaleness-notion.md)
- [Affine combinations of mutual neighbours in a manifold](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/affine-combinations-in-a-manifold.md)
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)

## Proof depends on

- [Properties of the neighbour relations of a manifold](../../synthetic-differential-topology/open-inclusions-and-manifolds/properties-of-the-neighbour-relations.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §2.7, the extension of maps on $k$-monads to open subsets before
  Proposition 2.7.4 (by the KL axiom for $D_k(m)$), Propositions 2.7.4 and 2.7.5; §4.4, the use of the
  $W$-valued case in the proof of Proposition 4.4.1. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
