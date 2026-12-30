# Ternary simulation over all binary starts

Fix a finite circuit with binary input $a$ and complete network of
$m\ge 0$ coordinates. Use the uncertainty order, with unknown above the
two incomparable bits, for all joins. Let $O(q)$ be the multiple-winner
outcomes from binary start $q$. Write $G$ for the excitation map
extended separately in each coordinate by agreement over binary fillings.
Let $A(q)$ be the stationary value of iterating $x\mapsto x\vee G(x)$
from $q$. For $G(z)\le z$, let $B(z)$ be the stationary value of
iterating $G$ from $z$.

With $\Omega$ the all-unknown vector, the following vectors coincide.

$$
B(\Omega)
=\bigvee_{q\in\{0,1\}^m} B(A(q))
=\bigvee_{q\in\{0,1\}^m}\ \bigvee_{y\in O(q)} y.
$$

Identifying unknown with $\bot$ in the opposite information order,
this vector is the least network fixed point. Its roots give the least
solution of the equations with negation and parallel disjunction.
There is one binary start even for $m=0$.

## Expansion

Check the use of a single start attaining $\Omega$ and monotonicity of
the B iterates without assuming preservation of joins. Compare agreement
on any designated subset of outputs with agreement on every coordinate.
Check the relation to stabilization for different positive delay bounds
via arbitrarily late visits.

## Depends on

- [Complete network of a Boolean equation system](complete-network-of-a-boolean-equation-system.md)
- [Constructive circuits versus logical correctness](constructive-boolean-circuits-and-logical-correctness.md)
- [Termination of ternary Algorithms A and B](ternary-simulation-termination.md)
- [Multiple-winner outcomes after non-transient cycles](multiple-winner-outcomes.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)
- [Least fixed point of a Scott-continuous map](../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/lfp.md)

## Proof depends on

- [A binary start giving all unknowns in Algorithm A](all-unknowns-from-a-binary-start.md)
- [Algorithm B and the join of outcomes](algorithm-b-outcomes.md)
- [Fixed points of the complete network and its equations](complete-network-fixed-points.md)

## Related topics

- [Outcomes and arbitrarily late visits](outcomes-and-arbitrarily-late-visits.md)
- [Constructiveness and bounded stabilization of complete networks](constructiveness-iff-uniform-stabilization.md)

## Sources

The result is derived here. The reference is for background on the model.

- T. R. Shiple, [*Formal Analysis of Synchronous Circuits*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-76.pdf), Berkeley dissertation (1996), UCB/ERL M96/76, Definition 2.20 and Theorems 2.22 and 2.24, and §2.7.1, pp. 92–95 (not read; unverified).
