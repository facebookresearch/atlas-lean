# Bruhat functions for closed subgroups

Let $G$ be a second-countable locally compact Hausdorff group, $H$ a closed
subgroup, and fix a left Haar measure $dh$ on $H$. A Bruhat function with uniform
translation continuity is a nonnegative continuous function $\alpha:G\to\mathbb R$
such that

$$
\int_H\alpha(sh)\,dh=1\quad(s\in G),
$$

$\operatorname{supp}\alpha\cap CH$ is compact for every compact $C\subseteq G$,
and

$$
\lim_{g\to e}\sup_{s\in G}
\int_H|\alpha(g^{-1}sh)-\alpha(sh)|\,dh=0.
$$

## Construction

The last condition is uniform in the coset parameter. All fibre integrals use the fixed left Haar measure.

## Depends on

- [Topological groups](../../../../../../Topology/topological-groups/topological-group.md)
- [Continuous maps](../../../../../../Topology/topological-spaces/continuous-map.md)
- [Compact spaces](../../../../../../Topology/topological-spaces/compact-space.md)
- [Haar measures](../../../../../../MeasureTheory/haar-measure/is-haar-measure.md)

## Sources

- Bruce Blackadar, K-Theory for Operator Algebras, second edition, Cambridge University Press, 1998 — [checked edition](https://bruceblackadar.com/Mathematics/book6.pdf), Theorem 20.5.4 operator formula and scalar function conditions, pp.209–210.
- Siegfried Echterhoff, Crossed Products and the Mackey–Rieffel–Green Machine, same published book, 2017 — [checked edition](https://arxiv.org/abs/1006.4975v4), Bruhat section definition in §7.1, p.37.
