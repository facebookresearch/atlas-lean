# Termination of ternary Algorithms A and B

Fix a binary network with $m\ge 0$ state coordinates and fixed input,
allowing an empty input tuple.
In the uncertainty order on $\{0,1,\mathsf u\}$, the incomparable bits
are below $\mathsf u$. Order vectors coordinatewise. The join of a
nonempty family keeps a common bit in each coordinate and gives
$\mathsf u$ otherwise. Write $\Omega$ for the all-unknown vector.

Let $G$ extend the binary excitation map, one coordinate function at a
time. At $x$, each $G_i(x)$ is the join of the bits excited at $i$ over
all independent binary fillings of the unknowns of $x$.

- Algorithm A starts at any binary $q$ and iterates $x\mapsto x\vee G(x)$.
  Write $A(q)$ for the stationary value.
- Algorithm B starts at any ternary $z$ with $G(z)\le z$, including
  $\Omega$ or $A(q)$, and iterates $x\mapsto G(x)$. Write $B(z)$
  for its stationary value.

The A sequence is increasing and the B sequence decreasing, both in
the weak sense. Each reaches its stationary value after at most $m$
updates. For $m=0$ both values are the empty tuple.

## Expansion

Check monotonicity by inclusion of binary fillings and verify termination
in both directions, including the admissibility of the output of A as
an initial vector for B. Keep this order separate from the order used
to tabulate gate values.

## Depends on

- [Binary gate networks and unstable variables](binary-gate-networks.md)
- [Ternary extension of a Boolean function](ternary-extension-of-a-boolean-function.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

None.

## Sources

The result is derived here. The reference is for background on the model.

- T. R. Shiple, [*Formal Analysis of Synchronous Circuits*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-76.pdf), Berkeley dissertation (1996), UCB/ERL M96/76, §2.3.3, Figure 2.17 and Theorems 2.17 and 2.19 (not read; unverified).
