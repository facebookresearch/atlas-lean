# Constructive circuits are exactly those that stabilize for all delays

Constructive logic matches electrical behaviour exactly: a possibly cyclic combinational circuit settles to a stable value for every choice of gate and wire delays precisely when it is constructive for the given input.

**Theorem.** Let $C$ be a circuit and $I$ an input assignment. Then $C$ with input $I$ electrically stabilizes in bounded time for all gate and wire delays, in the up-bounded inertial delay model, if and only if $C$ is constructive for $I$.

So a constructive cyclic circuit behaves electrically like an acyclic one, and constructive cyclic circuits can be called combinational. Logical correctness is not enough: *Hamlet*, $X = X \mathbin{\mathtt{or}} \mathtt{not}\,X$, has the unique Boolean solution $X = 1$, yet with an identity gate of delay $3$ in the loop, delay-free wires and all wires initially $0$, its output oscillates between $0$ and $1$ forever. Well-behavedness is therefore a structural property: Hamlet and the constant circuit $X = 1$ compute the same Boolean function, but only the second is constructive.

The proof proceeds through the asynchronous analysis of circuits with delays bounded above. After a bounded time only non-transient states of the wires can be reached; these are computed by a state-transition semantics abstracting from delays; a ternary simulation over $\{0, 1, \bot\}$ computes the least upper bound of the reachable non-transient states; and that least upper bound contains only $0$ and $1$, identifying a unique stable state, exactly when the circuit is constructive for $I$.

For circuits with registers, constructiveness for every input and reachable state of the combinational part can be checked by fixpoint computations in a symbolic version of the ternary semantics, which also yield an equivalent acyclic circuit.

## Depends on

- [Constructive circuits versus logical correctness](constructive-boolean-circuits-and-logical-correctness.md)

## Proof depends on

- [Constructive circuits versus logical correctness](constructive-boolean-circuits-and-logical-correctness.md)

## Expansion

- Bounded-time lemma: in the up-bounded inertial delay model, after a bounded time only non-transient wire states are reachable.
- Delay-abstracting state-transition analysis computes the reachable non-transient states.
- Ternary simulation over {0, 1, bottom} computes the least upper bound of the reachable non-transient states.
- Characterization: that least upper bound is binary iff the circuit is constructive for the input.

## Sources

- [G. Berry, "The foundations of Esterel", Chapter 14 of G. Plotkin, C. Stirling and M. Tofte (eds.), *Proof, Language, and Interaction: Essays in Honour of Robin Milner*, MIT Press, 2000 (listed on the Esterel main-papers page)](http://www-sop.inria.fr/meije/esterel/doc/main-papers.html): Section 5.5 (electrical propagation; the Hamlet oscillation with an identity gate of delay 3) and Section 5.6, Theorem 1 and its proof sketch (bounded-time reachability of non-transient states, ternary analysis computing their least upper bound, Shiple's characterization)
- [T. R. Shiple, G. Berry and H. Touati, "Constructive analysis of cyclic circuits", in *Proceedings of the European Design and Test Conference (ED&TC 1996)*, IEEE, 1996, pp. 328–333](https://doi.org/10.1109/EDTC.1996.494321): Section 1.2 (the electrical definition via the inertial delay model, equivalent to the logical and semantical ones; $x = x + \bar x$ as a structural counterexample), Section 3 (ternary symbolic simulation for circuits without latches) and Section 4 (circuits with latches: care inputs and reachable states)
