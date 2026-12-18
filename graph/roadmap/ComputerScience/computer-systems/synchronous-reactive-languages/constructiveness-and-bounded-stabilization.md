# Constructiveness and bounded stabilization of complete networks

Fix a finite Boolean circuit $C$, possibly with feedback, and a binary input assignment $a$. The target is to relate two tests at this **same input**:

- Does the least fixed point of the circuit equations in Scott's Booleans give a bit to every variable?
- For a given $D>0$, is there a single binary state $s$ and a finite time $T\ge 0$ such that, for every binary initial state and every history with input held at $a$ and inertial delays bounded above by $D$, the network is in state $s$ at all times $t>T$?

The second test concerns the entire network, not just selected outputs. The desired equivalence includes identifying the gate values in $s$ with the values of their subexpressions, the wire values with those of their drivers, and the equation outputs with the unique Boolean solution. The time bound may depend on $D$; the question of independence concerns the test itself.

## Depends on

- [Constructive circuits versus logical correctness](constructive-boolean-circuits-and-logical-correctness.md)
- [Binary gate networks and unstable variables](binary-gate-networks.md)
- [Least fixed point of a Scott-continuous map](../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/lfp.md)

## Proof depends on

- [General multiple-winner transitions](general-multiple-winner-transitions.md)
- [Ternary extension of a Boolean function](ternary-extension-of-a-boolean-function.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/supremum.md)

## Expansion

1. Specify the translation from equations to a complete network. Account for each occurrence of negation or disjunction, an identity gate for a bare variable or input, a separate wire per argument, and a delayed copy of each input. Include circuits without inputs or without gates, outside the positive-index convention of the network page.
2. Define up-bounded inertial delays and histories, including the intervals on which a change is enabled, the response deadline, a stable last state for finite histories and exclusion of infinitely many changes in bounded time. Distinguish occurrence beyond a given cutoff from occurrence arbitrarily late. Check the proposed cutoff $(2^m-2)D$ for $m$ delay elements, including the endpoint, the cases $m=0,1$ and acyclic circuits, before using it as a uniform bound.
3. Define which cycles of the multiple-winner relation are non-transient and which states can be reached through such a cycle. Establish when these outcomes coincide with the timed non-transient states and whether changing $D$ preserves them.
4. For complete networks and a fixed binary start, establish separately that Algorithm A computes the join of reachable states and that B, started at A's result, computes the join of outcomes. Specify the order with the unknown above both bits, the extension of each excitation separately and the termination proofs. Justify the step from all binary starts to running B from the all-unknown vector, including the join over all starts. Compare agreement on designated outputs with agreement on the whole state.
5. Relate that last iteration to the least fixed point in the opposite, information order. Justify eliminating the extra input, wire and subexpression coordinates. Test the quantifiers on $X=X$ and distinguish uniqueness of a Boolean solution from stabilization on Hamlet, $X=X\lor\neg X$. Separate examples with delay-free wires from the complete-network model.

## Sources

- S. A. Edwards, [*Making Cyclic Circuits Acyclic*](https://www.cs.columbia.edu/~sedwards/papers/edwards2003making.pdf), DAC 2003, §1, p. 159: the fixed-input test starting with unknown internal nodes, its least-fixed-point interpretation and the connection to unique stabilization. This overview does not supply the numerical cutoff or the translation proof.
- T. R. Shiple, [*Formal Analysis of Synchronous Circuits*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-76.pdf), Berkeley dissertation (1996), UCB/ERL M96/76. Guide to the model and proof steps: §§2.3.1–2.3.2, Definitions 2.1, 2.3, 2.5, 2.6, 2.9 and 2.11 and Theorems 2.12 and 2.15 for vertices, delays, histories, the cutoff and outcomes; §2.3.3, Figure 2.17 and Theorems 2.17 and 2.19 for ternary simulation; Definition 2.20, Theorems 2.22 and 2.24 and §2.7.1, pp. 92–95 for output stability, changes of bound and the all-unknown start. These are leads for the expansion, not a proof of the target as posed here.
- G. Berry, [*The Foundations of Esterel*](https://doi.org/10.7551/mitpress/5641.003.0021), in *Proof, Language, and Interaction*, MIT Press (2000), for Hamlet and the stabilization criterion, §5.5, Figure 5 and §5.6, Theorem 1 (not read; unverified).
- T. R. Shiple, G. Berry and H. Touati, [*Constructive Analysis of Cyclic Circuits*](https://doi.org/10.1109/EDTC.1996.494321), ED&TC 1996, pp. 328–333, for logical correctness versus electrical stabilization, §1.2 (not read; unverified).
