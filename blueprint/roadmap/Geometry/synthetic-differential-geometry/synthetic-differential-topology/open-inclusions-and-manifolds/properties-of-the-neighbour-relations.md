# Properties of the neighbour relations of a manifold

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds.
Let $M$ be an $n$-dimensional manifold and $k\geq1$.

1. The relation $\sim_k$ on $M$ is reflexive and symmetric.
2. Every open subobject $N\subseteq M$ is a manifold, it is stable under $\sim_k$ ($x\in N$ and
   $x\sim_ky$ imply $y\in N$), and its inclusion preserves and reflects $\sim_k$.
3. Every map $f:M\to M'$ of manifolds preserves $\sim_k$: $x\sim_ky$ implies $f(x)\sim_kf(y)$.

## Depends on

- [The neighbour relations of a manifold](neighbour-relations-of-a-manifold.md)
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)

## Proof depends on

- [The neighbour relations of a vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/neighbour-relation.md)
- [Open subobjects of a vector space are stable under the neighbour relations](opens-are-formally-open.md)
- [Taylor expansion of maps into Kock–Lawvere vector spaces](../../synthetic-calculus-and-integration/differentials-and-the-chain-rule/taylor-expansion-in-kl-vector-spaces.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §2.1, the properties of $\sim_k$, of open subspaces, and the preservation of $\sim_k$ by maps, which follows from Corollary 1.4.5; §1.4, Corollary 1.4.5. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
