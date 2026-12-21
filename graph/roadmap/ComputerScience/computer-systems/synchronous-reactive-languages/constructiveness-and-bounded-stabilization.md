# Constructiveness and bounded stabilization of complete networks

Fix a finite circuit $C$ of Boolean equations with a binary input assignment $a$. Use negation and parallel disjunction as on the constructive circuits page, expanding conjunctions first. Recursion through variables is allowed. There is one equation per variable.

**Complete network.** Use one gate per occurrence of negation or disjunction and an identity gate for a right-hand side consisting of a single input or variable. Each variable is represented by its equation's root gate. Each input has a delayed copy. Give each argument position its own wire, driven by the corresponding input copy, variable root or subexpression gate. Every input copy, gate and wire has one binary state coordinate. Its excitation is respectively the fixed input bit, the gate operation on its incoming wire bits, or the bit at the wire's driver. Empty input and equation sets are allowed.

**History convention.** Let $D>0$ be real. A history is a right-continuous piecewise constant binary state on $[0,\infty)$, with arbitrary initial state and finitely many changes on each bounded interval. Following Shiple's Definitions 2.5 and 2.9 for the delay and history model, use the following initial-time and endpoint conventions here. For every coordinate:

- A change to $b$ at $t>0$ requires some $0\le v<t$ such that throughout $[v,t)$ the excitation is $b$ and the coordinate is $1-b$. Simultaneous changes use the state before the change.
- If the excitation is $b$ throughout $[u,u+D)$, with $u\ge 0$, the coordinate is $b$ at $u+D$.

**Statement (derived here).** For each $D>0$, $C$ is constructive for $a$ if and only if there are a binary network state $s$ and a finite $T\ge 0$ such that every history with this input and bound is in $s$ at every $t>T$. Constructive means that the least fixed point of the equations in Scott's Booleans gives a bit to every variable. The test concerns the whole network, not just designated outputs. Its truth is independent of $D$; the time bound may depend on $D$. When it holds, $s$ gives each input copy its input, each gate the value of its subexpression in the least fixed point, and each wire its driver's value. The roots give the unique Boolean solution.

## Depends on

- [Constructive circuits versus logical correctness](constructive-boolean-circuits-and-logical-correctness.md)
- [Binary gate networks and unstable variables](binary-gate-networks.md)
- [Least fixed point of a Scott-continuous map](../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/lfp.md)

## Proof depends on

- [General multiple-winner transitions](general-multiple-winner-transitions.md)
- [Ternary extension of a Boolean function](ternary-extension-of-a-boolean-function.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Expansion

Record the history and translation definitions as separate prerequisites. For the direct argument, formalize propagation of determined bits along the finite iteration from all unknowns and the simultaneous changes allowed by the delay convention. For comparison with the route via outcomes and ternary simulation, keep the following checks separate from the direct argument:

1. Specify the translation from equations to a complete network. Account for each occurrence of negation or disjunction, an identity gate for a bare variable or input, a separate wire per argument, and a delayed copy of each input. Include circuits without inputs or without gates, outside the positive-index convention of the network page.
2. Define up-bounded inertial delays and histories, including the intervals on which a change is enabled, the response deadline, a stable last state for finite histories and exclusion of infinitely many changes in bounded time. For $m$ delay elements, distinguish the proposed cutoff $(2^m-2)D$ from the existence of some uniform bound. Treat the empty network separately, without taking a maximum over no delays. For $m=1$, test the zero cutoff against a delayed input initially $0$, held at input $1$, with a change at $D/2$: compare the state at $D/4$ with the multiple-winner outcomes. Check acyclic circuits as well.
3. For fixed input and initial state, prove the correspondence between outcomes and arbitrarily late occurrences: for every $L\ge 0$ some admissible history visits the state at a time $t>L$. The history may depend on $L$. Specify the non-transient cycle condition and include states reachable after leaving such a cycle, not only states on it. Compare the outcomes at different positive values of $D$.
4. For complete networks and a fixed binary start, establish separately that Algorithm A computes the join of reachable states and that B, started at A's result, computes the join of outcomes. Specify the order with the unknown above both bits, the extension of each excitation separately and the termination proofs. For each input of a complete network, construct a binary start for which A returns the all-unknown vector. Use this witness and monotonicity of B's iterates to show that B from that vector gives the join of the results of B after A over all binary starts, without assuming preservation of joins.
5. For the complete network, relate B from the all-unknown vector to the least fixed point in the opposite, information order. Project network fixed points to the equation outputs and reconstruct network fixed points from circuit solutions by filling in delayed inputs, wires and subexpression values. Prove that these maps are inverse and order-preserving and that reconstruction preserves binary values. Distinguish agreement on designated outputs from agreement on every state coordinate. Test the quantifiers on $X=X$ and distinguish uniqueness of a Boolean solution from stabilization on Hamlet, $X=X\lor\neg X$. Separate examples with delay-free wires from the complete-network model.

## Sources

The network-wide equivalence for the history convention above is derived here. The references below give background and conventions, not a proof of this formulation.

- S. A. Edwards, [*Making Cyclic Circuits Acyclic*](https://www.cs.columbia.edu/~sedwards/papers/edwards2003making.pdf), DAC 2003, §1, p. 159: the fixed-input test starting with unknown internal nodes, its least-fixed-point interpretation and the connection to unique stabilization. This overview does not supply the numerical cutoff or the translation proof.
- T. R. Shiple, [*Formal Analysis of Synchronous Circuits*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-76.pdf), Berkeley dissertation (1996), UCB/ERL M96/76. Guide to the model and proof steps: §§2.3.1–2.3.2, Definitions 2.1, 2.3, 2.5, 2.6, 2.9 and 2.11 and Theorems 2.12 and 2.15 for vertices, delays, histories, the cutoff and outcomes; §2.3.3, Figure 2.17 and Theorems 2.17 and 2.19 for ternary simulation; Definition 2.20 and Theorems 2.22 and 2.24 for output stability and changes of bound; §2.7.1, pp. 92–95, Propositions 2.81 and 2.84 and Lemmas 2.82–2.83 for the complete-network witness, monotonicity and comparison on outputs. Theorem 2.12 and the convention after it use the fixed cutoff $(2^m-2)D$, not the arbitrarily late test proposed here. These are leads for the expansion, not a proof of the target as posed here.
- G. Berry, [*The Foundations of Esterel*](https://doi.org/10.7551/mitpress/5641.003.0021), in *Proof, Language, and Interaction*, MIT Press (2000), for Hamlet, §5.5 and Figure 5, and for the related stabilization criterion, §5.6, Theorem 1 (not read; unverified).
- T. R. Shiple, G. Berry and H. Touati, [*Constructive Analysis of Cyclic Circuits*](https://doi.org/10.1109/EDTC.1996.494321), ED&TC 1996, pp. 328–333, for logical correctness versus electrical stabilization, §1.2 (not read; unverified).
