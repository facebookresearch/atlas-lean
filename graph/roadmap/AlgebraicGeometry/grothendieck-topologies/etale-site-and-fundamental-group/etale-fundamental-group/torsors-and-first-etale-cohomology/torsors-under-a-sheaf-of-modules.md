# Torsors under a sheaf of modules

Let $(\mathcal{C}, J)$ be a site, $R$ a ring and $M$ a sheaf of $R$-modules on $\mathcal{C}$. An
*$M$-torsor* is a sheaf of sets $P$ on $\mathcal{C}$ with maps
$P(U) \times M(U) \to P(U)$, $(p, m) \mapsto p \cdot m$, for every object $U$, such that:

1. $p \cdot 0 = p$ and $p \cdot (m + m') = (p \cdot m) \cdot m'$;
2. the action commutes with restriction along every morphism of $\mathcal{C}$;
3. for every $p \in P(U)$ the map $M(U) \to P(U)$, $m \mapsto p \cdot m$, is bijective;
4. every object $U$ has a covering sieve on whose members $V$ the set $P(V)$ is nonempty.

A morphism of $M$-torsors is a morphism of sheaves of sets compatible with the actions. The *trivial
torsor* is $M$ itself, as a sheaf of sets, with $M$ acting by addition. For an automorphism $s$ of
$M$, the *twist* $P^s$ is $P$ with $m$ acting as $p \mapsto p \cdot s(m)$.

This is the case of torsors under a sheaf of groups
([Is Torsor](../../../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/sheaf-torsor-groupoids/is-torsor.md))
in which the sheaf of groups is the underlying sheaf of abelian groups of a sheaf of $R$-modules:
giving an $M$-torsor is equivalent to giving a torsor under that sheaf of groups, through the
equivalence that keeps the sheaf of sets $P$ and its action. In Stacks' terms
it is Definition 21.4.1 for an abelian sheaf, written with a right action; for $R = \mathbb{Z}$ the
sheaves of $R$-modules are the abelian sheaves.

## Depends on

- [Is Torsor](../../../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/sheaf-torsor-groupoids/is-torsor.md),
  the general notion of a torsor under a sheaf of groups, of which this is the case of a sheaf of
  modules

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Definition 21.4.1 (Tag 03AH), pseudo torsors, torsors, their morphisms and the trivial torsor.
