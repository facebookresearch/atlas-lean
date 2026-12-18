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
2. Define up-bounded inertial delays and histories, including the intervals on which a change is enabled, the response deadline, a stable last state for finite histories and exclusion of infinitely many changes in bounded time. For $m$ delay elements, distinguish the proposed cutoff $(2^m-2)D$ from the existence of some uniform bound. Treat the empty network separately, without taking a maximum over no delays. For $m=1$, test the zero cutoff against a delayed input initially $0$, held at input $1$, with a change at $D/2$: compare the state at $D/4$ with the multiple-winner outcomes. Check acyclic circuits as well.
3. For fixed input and initial state, prove the correspondence between outcomes and arbitrarily late occurrences: for every $L\ge 0$ some admissible history visits the state at a time $t>L$. The history may depend on $L$. Specify the non-transient cycle condition and include states reachable after leaving such a cycle, not only states on it. Establish whether changing $D$ preserves the outcomes of this timed test.
4. For complete networks and a fixed binary start, establish separately that Algorithm A computes the join of reachable states and that B, started at A's result, computes the join of outcomes. Specify the order with the unknown above both bits, the extension of each excitation separately and the termination proofs. For each input of a complete network, construct a binary start for which A returns the all-unknown vector. Use this witness and monotonicity of B's iterates to show that B from that vector gives the join of the results of B after A over all binary starts, without assuming preservation of joins.
5. For the complete network, relate B from the all-unknown vector to the least fixed point in the opposite, information order. Project network fixed points to the equation outputs and reconstruct network fixed points from circuit solutions by filling in delayed inputs, wires and subexpression values. Prove that these maps are inverse and order-preserving and that reconstruction preserves binary values. Distinguish agreement on designated outputs from agreement on every state coordinate. Test the quantifiers on $X=X$ and distinguish uniqueness of a Boolean solution from stabilization on Hamlet, $X=X\lor\neg X$. Separate examples with delay-free wires from the complete-network model.

## Sources

- S. A. Edwards, [*Making Cyclic Circuits Acyclic*](https://www.cs.columbia.edu/~sedwards/papers/edwards2003making.pdf), DAC 2003, §1, p. 159: the fixed-input test starting with unknown internal nodes, its least-fixed-point interpretation and the connection to unique stabilization. This overview does not supply the numerical cutoff or the translation proof.
- T. R. Shiple, [*Formal Analysis of Synchronous Circuits*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-76.pdf), Berkeley dissertation (1996), UCB/ERL M96/76. Guide to the model and proof steps: §§2.3.1–2.3.2, Definitions 2.1, 2.3, 2.5, 2.6, 2.9 and 2.11 and Theorems 2.12 and 2.15 for vertices, delays, histories, the cutoff and outcomes; §2.3.3, Figure 2.17 and Theorems 2.17 and 2.19 for ternary simulation; Definition 2.20 and Theorems 2.22 and 2.24 for output stability and changes of bound; §2.7.1, pp. 92–95, Propositions 2.81 and 2.84 and Lemmas 2.82–2.83 for the complete-network witness, monotonicity and comparison on outputs. Definition 2.11 uses a fixed cutoff, not the arbitrarily late test proposed here. These are leads for the expansion, not a proof of the target as posed here.
- G. Berry, [*The Foundations of Esterel*](https://doi.org/10.7551/mitpress/5641.003.0021), in *Proof, Language, and Interaction*, MIT Press (2000), for Hamlet and the stabilization criterion, §5.5, Figure 5 and §5.6, Theorem 1 (not read; unverified).
- T. R. Shiple, G. Berry and H. Touati, [*Constructive Analysis of Cyclic Circuits*](https://doi.org/10.1109/EDTC.1996.494321), ED&TC 1996, pp. 328–333, for logical correctness versus electrical stabilization, §1.2 (not read; unverified).
