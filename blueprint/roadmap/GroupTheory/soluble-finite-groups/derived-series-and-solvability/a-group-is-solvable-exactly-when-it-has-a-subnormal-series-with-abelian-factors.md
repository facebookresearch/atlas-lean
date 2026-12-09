# A group is solvable exactly when it has a subnormal series with abelian factors

Let $G$ be a group. Then $G$ is solvable, meaning that its derived series reaches the trivial subgroup, if and only if there are $n \ge 0$ and subgroups

$$
G = G_0 \ge G_1 \ge \cdots \ge G_n = 1
$$

such that each $G_{i+1}$ is normal in $G_i$ and each quotient $G_i / G_{i+1}$ is abelian. For any such series, $G^{(i)} \le G_i$ for every $0 \le i \le n$, so the derived series is a shortest series of this kind.

## Expansion

Statement prerequisites:

- [Solvable group](../solvable-group.md), for solvability through the derived series
- [Normal subgroup](../../group-basics/normal-subgroup.md), for the subnormality condition
- [Quotient group by a normal subgroup](../../group-basics/quotient-group.md), for the factors
- [Abelian group](../../group-basics/abelian-group.md), for abelian factors
- [Derived series](derived-series.md), for $G^{(i)}$

Proof prerequisites:

- [Terms of the derived series are characteristic](terms-of-the-derived-series-are-characteristic.md), so that the derived series is itself such a series
- [A quotient is abelian exactly when the normal subgroup contains the commutator subgroup](../../commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/a-quotient-is-abelian-exactly-when-the-normal-subgroup-contains-the-commutator-subgroup.md), for $G^{(i)} \le G_i$ by induction: $G_i / G_{i+1}$ abelian gives $[G_i, G_i] \le G_{i+1}$

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 6, "Solvable groups", p. 90 (solvable series), and Proposition 6.10 with its proof, p. 92.
