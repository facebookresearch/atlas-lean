# Constructive circuits are exactly those that stabilize for all delays

Constructive logic matches electrical behaviour exactly: a possibly cyclic circuit with a delay on every gate and wire settles, from every initial state and under every choice of delays, into one and the same stable state precisely when it is constructive for the given input.

**Network of a circuit.** Write $C$'s equations with $\mathtt{not}$ and $\mathtt{or}$ only. Its network has one gate for each occurrence of $\mathtt{not}$ or $\mathtt{or}$ in the right-hand sides, an identity gate for each equation whose right-hand side is a single variable or input, and one input element for each input; the gate at the top of the right-hand side of $X = e$ computes $X$. For each argument of each gate there is one wire, from the element computing that argument (an input element, the gate computing a variable, or the gate of a subexpression) to the gate.

**Delay model.** Give every gate, wire and input element of the network its own delay element, so that each has a binary *state variable* $s_i$ (its current output) and an *excitation* $S_i$, the Boolean function of the state that it is driven towards. Each delay is *up-bounded inertial* with bound $D > 0$: a state variable changes only after its excitation has differed from it for some positive time, and it cannot differ from its excitation for $D$ units of time without changing. With the input held at $a$, a *history* from a binary initial state $b$ is a timed sequence of states starting at $b$ in which every delay element behaves in this way; no condition is placed on $b$. With $m$ state variables, every history has passed its transient phase by time $(2^m - 2)D$: a state is *non-transient* for $(a, b)$ if some history from $b$ is in it at some time after $(2^m - 2)D$.

**Theorem.** Let $C$ be a circuit and $a$ an input assignment. The following are equivalent:

1. there is one binary state $s$ of the network, an assignment of $0$ or $1$ to each of its elements, such that, for every binary initial state $b$ of the network, every history from $b$ with the input held at $a$ is in state $s$ at every time after $(2^m - 2)D$; that is, $s$ is the only non-transient state for $(a, b)$, for every $b$;
2. $C$ is constructive for $a$: in the least fixed point of $C$'s equations over Scott's Booleans $\{\bot, 0, 1\}$, with $\mathtt{not}$ and the parallel $\mathtt{or}$ as on the linked definition page, no variable is $\bot$.

When they hold, $s$ gives each gate the value of the subexpression it computes and each wire the value of the element that feeds it; reading off, for each variable $X$, the value in $s$ of the gate computing $X$ gives the unique Boolean solution of $C$'s equations for input $a$. The property does not depend on the bound $D$.

Fixing the initial state is not enough. The circuit $X = X$, whose network is an identity gate fed by a wire carrying its own output, has two Boolean solutions and is not constructive, yet from the all-$0$ state it never changes under any delays; from the all-$0$ and the all-$1$ initial states it stays in two different states, so condition 1 fails. Logical correctness is not enough either: *Hamlet*, $X = X \mathbin{\mathtt{or}} \mathtt{not}\,X$, has the unique Boolean solution $X = 1$, yet it is not constructive, and it can oscillate. Berry's Figure 5 gives a delay assignment for it, drawn with an identity gate of delay $3$ and delay-free wires, under which, with all wires initially $0$, the value of $X$ oscillates for ever between $0$ and $1$. Well-behavedness is therefore a structural property: Hamlet and the constant circuit $X = 1$ compute the same Boolean function, but only the second is constructive.

The proof goes through the asynchronous analysis of circuits with delays bounded above. The non-transient states are exactly the outcome states of a delay-free multiple-winner transition relation (Brzozowski and Seger); ternary simulation, run from the all-$\bot$ state with the input held at $a$, computes the least upper bound of the non-transient states over all initial states; and that least upper bound is binary, identifying a single state, exactly when the circuit is constructive for $a$.

## Depends on

- [Constructive circuits versus logical correctness](constructive-boolean-circuits-and-logical-correctness.md)

## Proof depends on

- [Constructive circuits versus logical correctness](constructive-boolean-circuits-and-logical-correctness.md)

## Expansion

- Definition page for the up-bounded inertial delay model, histories and non-transient states (Brzozowski and Seger), to be listed under Depends on once it exists.
- Bounded transient phase: with $m$ up-bounded delays of bound $D$, every state reached after $(2^m - 2)D$ is non-transient (Brzozowski and Seger).
- Non-transient states equal the outcome states of the general multiple-winner relation; ternary simulation (Algorithms A and B) computes the least upper bound of the outcome states.
- Equivalence for complete networks: the outputs are the same binary value in every non-transient state from every initial state iff ternary simulation from the all-unknown state yields that binary value (proved input by input).
- Correspondence between the ternary fixed point of a complete network (gates and wires as state variables) and the least fixed point of the circuit's gate equations in Scott's Booleans.

## Sources

- [T. R. Shiple, *Formal Analysis of Synchronous Circuits*, PhD dissertation, University of California at Berkeley, 1996 (Memorandum UCB/ERL M96/76)](http://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-76.pdf): Definition 2.1 (circuit graphs with input-delay, gate and wire vertices), Section 2.3.1 (Definition 2.5, up-bounded inertial delays; complete networks with a delay element on every vertex), Definition 2.11 and Theorem 2.12 (non-transient states, transient bound $(2^m-2)D$; no restriction on the initial state), Theorems 2.15–2.19 (outcome states; ternary simulation), Definition 2.20 (combinational output-stability: a unique output value for every starting state and all delays respecting the bounds), Theorem 2.22 (independence of the delay bound), Theorem 2.24 with its proof in Section 2.7.1 (equivalence with ternary simulation from the all-$\Phi$ state, input by input)
- [G. Berry, "The foundations of Esterel", Chapter 14 of G. Plotkin, C. Stirling and M. Tofte (eds.), *Proof, Language, and Interaction: Essays in Honour of Robin Milner*, MIT Press, 2000](http://www-sop.inria.fr/meije/esterel/doc/main-papers.html): Section 5.5 (electrical propagation; Hamlet does not stabilize for all gate and wire delays; Figure 5, an oscillation through a delay of 3 in the loop, drawn there as an identity gate with delay-free wires) and Section 5.6, Theorem 1 and its proof sketch (a circuit with a given input stabilizes in bounded time for all gate and wire delays iff it is constructive; proof attributed to Shiple)
- [G. Berry, "The foundations of Esterel", Chapter 14 of G. Plotkin, C. Stirling and M. Tofte (eds.), *Proof, Language, and Interaction: Essays in Honour of Robin Milner*, MIT Press, 2000, author's preprint of the chapter — readable copy](https://misc.lassi.io/2022/foundations-of-esterel.pdf)
- [T. R. Shiple, G. Berry and H. Touati, "Constructive analysis of cyclic circuits", in *Proceedings of the European Design and Test Conference (ED&TC 1996)*, IEEE, 1996, pp. 328–333](https://doi.org/10.1109/EDTC.1996.494321): Section 1.2 (unique Boolean solution versus electrical stabilization to unique values, the circuit $x = x + \bar x$, the electrical definition via the inertial delay model requiring stabilization for all delays)
- [T. R. Shiple, G. Berry and H. Touati, "Constructive analysis of cyclic circuits", in *Proceedings of the European Design and Test Conference (ED&TC 1996)*, IEEE, 1996, pp. 328–333 — readable copy](https://cecs.uci.edu/~papers/compendium94-03/papers/1996/edt96/pdffiles/07a_1.pdf)
