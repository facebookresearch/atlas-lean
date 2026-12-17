# An event-recording gadget simulates a simultaneous reset

Let $X$ be a finite clock set and $\Sigma$ a finite action alphabet. Consider a timed edge from $\ell$ to $\ell'$ labeled $a\in\Sigma$, with a guard $g$ on $X$ and reset set $R\subseteq X$. Guards are conjunctions of comparisons of individual clocks with integers. Choose an enumeration $R=\{x_1,\ldots,x_k\}$ without repetitions, a distinct fresh clock $y_b$ for each $b\in\Sigma$, and a distinct fresh action $r_x$ for each $x\in X$. Replace the edge by a chain from $\ell$ to $\ell'$ with $k$ intermediate locations distinct from the endpoints and one another. Its first edge has label $a$, guard $g$, and resets only $y_a$. For $1\le i\le k$, the next edge has label $r_{x_i}$, guard $y_a=0$, and resets only $x_i$. Thus when $k=0$ the first edge goes directly to $\ell'$. Clocks increase at unit rate during nonnegative delays, guards are tested before resets, and a reset sets a clock to zero. Starting just before the first edge at a nonnegative valuation $v$ of the old and fresh clocks, the chain can be traversed if and only if the restriction of $v$ to $X$ satisfies $g$. In every completed traversal, all reset actions occur at the time of the $a$-action, and on arrival at $\ell'$ each $x\in R$ has value zero while each $x\in X\setminus R$ retains its value $v(x)$.

## Depends on

- [Timed Büchi automata and timed regular languages](../../../../TheoryOfComputation/omega-automata-and-games/timed-automata/timed-buchi-automata.md)

## Proof depends on

None.

## Sources

- Franck Cassez, "The dark side of timed opacity", Advances in Information Security and Assurance (ISA 2009), doi:10.1007/978-3-642-02617-1_3, Section 4.1, proof of Theorem 3 and Figure 3.
