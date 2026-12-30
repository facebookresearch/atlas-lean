# Arc consistency with asymmetric constraints

Let $P$ be a [binary constraint satisfaction problem](../ac-3-algorithm/binary-csp.md)
on two distinct variables $x,y$ with value set $\{0,1\}$ and
$\mathrm{dom}(x)=\mathrm{dom}(y)=\{0,1\}$. List exactly the arcs $(x,y)$ and $(y,x)$.
The constraint on $(x,y)$ allows exactly the pairs of equal values. The constraint on
$(y,x)$ allows exactly the pairs of different values. Both self-constraints allow all pairs.

Then every listed arc has its reverse listed, and $P$ fails
[symmetry](../ac-3-algorithm/symmetric.md). The domains are
[node consistent](node-consistent.md), and both arcs are
[consistent](../ac-3-algorithm/arc-consistent.md). Yet $P$ fails
[$2$-consistency](kconsistent.md) and hence [strong $2$-consistency](strongly-kconsistent.md).
The assignment $x=0$ has no extension to $y$ satisfying both arcs.

## Depends on

- [Binary constraint satisfaction problem](../ac-3-algorithm/binary-csp.md)
- [Symmetric binary CSP](../ac-3-algorithm/symmetric.md)
- [Node consistency](node-consistent.md)
- [Arc consistency](../ac-3-algorithm/arc-consistent.md)
- [k-consistency](kconsistent.md)
- [Strong k-consistency of a binary CSP](strongly-kconsistent.md)

## Proof depends on

- [Partial solution](is-partial-solution.md)

## Expansion

Check that the two constraints violate symmetry and that each value has support on its
outgoing arc. Verify that $x=0$ alone is a partial solution and that neither value of $y$
extends it to a solution of both constraints.

## Sources

- The linked pages supply the definitions. The counterexample and its proof are derived here.
