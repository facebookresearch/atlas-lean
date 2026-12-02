# Constructive circuits are exactly those that stabilize for all delays

Constructive logic matches electrical behaviour exactly: a possibly cyclic circuit with a delay on every gate and wire settles, from every initial state and under every choice of delays, into one and the same stable state precisely when it is constructive for the given input.

**Delay model.** Give every gate and every wire of the circuit its own delay element, so that each has a binary *state variable* $s_i$ (its current output) and an *excitation* $S_i$, the Boolean function of the state that it is driven towards. Each delay is *up-bounded inertial* with bound $D > 0$: a state variable changes only after its excitation has differed from it for some positive time, and it cannot differ from its excitation for $D$ units of time without changing. With the input held at $a$, a *history* from a binary initial state $b$ is a timed sequence of states starting at $b$ in which every delay element behaves in this way; no condition is placed on $b$. With $m$ state variables, every history has passed its transient phase by time $(2m - 2)D$: a state is *non-transient* for $(a, b)$ if some history from $b$ is in it at some time after $(2m - 2)D$.

**Theorem.** Let $C$ be a circuit and $a$ an input assignment. The following are equivalent:

1. there is one binary state $s$ such that, for every binary initial state $b$ of the gates and wires, every history from $b$ with the input held at $a$ is in state $s$ at every time after $(2m - 2)D$; that is, $s$ is the only non-transient state for $(a, b)$, for every $b$;
2. $C$ is constructive for $a$: in the least fixed point of $C$'s equations over Scott's Booleans $\{\bot, 0, 1\}$, with $\mathtt{not}$ and the parallel $\mathtt{or}$ as on the linked definition page, no variable is $\bot$.

When they hold, $s$ is the unique Boolean solution of $C$'s equations for input $a$. The property does not depend on the bound $D$.

Fixing the initial state is not enough. The circuit $X = X$ has two Boolean solutions and is not constructive, yet from the all-$0$ state it never changes under any delays; from the initial states with $X = 0$ and with $X = 1$ it stays in two different states, so condition 1 fails. Logical correctness is not enough either: *Hamlet*, $X = X \mathbin{\mathtt{or}} \mathtt{not}\,X$, has the unique Boolean solution $X = 1$, yet with delays $1$ on the $\mathtt{not}$ and $\mathtt{or}$ gates, an identity gate of delay $3$ in the loop, delay-free wires and all wires initially $0$, its output oscillates between $0$ and $1$ forever. Well-behavedness is therefore a structural property: Hamlet and the constant circuit $X = 1$ compute the same Boolean function, but only the second is constructive.

The proof goes through the asynchronous analysis of circuits with delays bounded above. The non-transient states are exactly the outcome states of a delay-free multiple-winner transition relation (Brzozowski and Seger); ternary simulation, run from the all-$\bot$ state with the input held at $a$, computes the least upper bound of the non-transient states over all initial states; and that least upper bound is binary, identifying a single state, exactly when the circuit is constructive for $a$.

## Depends on

- [Constructive circuits versus logical correctness](constructive-boolean-circuits-and-logical-correctness.md)

## Proof depends on

- [Constructive circuits versus logical correctness](constructive-boolean-circuits-and-logical-correctness.md)

## Expansion

- Definition page for the up-bounded inertial delay model, histories and non-transient states (Brzozowski and Seger), to be listed under Depends on once it exists.
- Bounded transient phase: with m up-bounded delays of bound D, every state reached after (2m - 2)D is non-transient (Brzozowski and Seger).
- Non-transient states equal the outcome states of the general multiple-winner relation; ternary simulation (Algorithms A and B) computes the least upper bound of the outcome states.
- Equivalence for complete networks: the outputs are the same binary value in every non-transient state from every initial state iff ternary simulation from the all-unknown state yields that binary value (proved input by input).
- Correspondence between the ternary fixed point of a complete network (gates and wires as state variables) and the least fixed point of the circuit's gate equations in Scott's Booleans.

## Sources

- [T. R. Shiple, *Formal Analysis of Synchronous Circuits*, PhD dissertation, University of California at Berkeley, 1996 (Memorandum UCB/ERL M96/76)](http://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-76.pdf): Section 2.3.1 (circuit graphs; Definition 2.5, up-bounded inertial delays; complete networks with a delay element on every vertex), Definition 2.11 and Theorem 2.12 (non-transient states, transient bound $(2m-2)D$; no restriction on the initial state), Theorems 2.15–2.19 (outcome states; ternary simulation), Definition 2.20 (combinational output-stability: a unique output value for every starting state and all delays respecting the bounds), Theorem 2.22 (independence of the delay bound), Theorem 2.24 with its proof in Section 2.7.1 (equivalence with ternary simulation from the all-$\Phi$ state, input by input)
- [G. Berry, "The foundations of Esterel", Chapter 14 of G. Plotkin, C. Stirling and M. Tofte (eds.), *Proof, Language, and Interaction: Essays in Honour of Robin Milner*, MIT Press, 2000](http://www-sop.inria.fr/meije/esterel/doc/main-papers.html): Section 5.5 (electrical propagation; Figure 5, the Hamlet oscillation with delays 1, 1 and 3) and Section 5.6, Theorem 1 and its proof sketch (a circuit with a given input stabilizes in bounded time for all gate and wire delays iff it is constructive; proof attributed to Shiple)
- [G. Berry, "The foundations of Esterel", Chapter 14 of G. Plotkin, C. Stirling and M. Tofte (eds.), *Proof, Language, and Interaction: Essays in Honour of Robin Milner*, MIT Press, 2000, author's preprint of the chapter — readable copy](https://misc.lassi.io/2022/foundations-of-esterel.pdf)
- [T. R. Shiple, G. Berry and H. Touati, "Constructive analysis of cyclic circuits", in *Proceedings of the European Design and Test Conference (ED&TC 1996)*, IEEE, 1996, pp. 328–333](https://doi.org/10.1109/EDTC.1996.494321): Section 1.2 (unique Boolean solution versus electrical stabilization to unique values, the circuit $x = x + \bar x$, the electrical definition via the inertial delay model requiring stabilization for all delays)
- [T. R. Shiple, G. Berry and H. Touati, "Constructive analysis of cyclic circuits", in *Proceedings of the European Design and Test Conference (ED&TC 1996)*, IEEE, 1996, pp. 328–333 — readable copy](https://cecs.uci.edu/~papers/compendium94-03/papers/1996/edt96/pdffiles/07a_1.pdf)
