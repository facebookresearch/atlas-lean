# Neural-network control systems

A controller maps the current state to a control vector. A plant uses both to compute the next state. Can an algorithm determine whether this loop ever reaches a given target?

- [Neural-network control systems](neural-network-control-systems.md)
- [NNCS reachability with a projection plant](projection-plant-reachability.md)
- [NNCS reachability is undecidable even for a projection plant](projection-plant-reachability-undecidable.md)
- [Undecidable NNCS reachability in three dimensions with six hidden layers](six-hidden-layer-reachability.md)
- [Undecidable NNCS reachability with one hidden layer](one-hidden-layer-reachability.md)
- [Safe-by-design models and runtime assurance](safe-models-and-runtime-assurance/README.md)

## The reduction

Schilling and Zimmermann encode a program line and two natural-number counters as a state in $\mathbb R^3$, starting at $(0,0,0)$. The instructions increment a counter, decrement it without going below zero, or jump if it is zero. Each nonhalting line has a separate part of the network. On machine configurations only the part selected by the line number performs an instruction; the output layer subtracts the extra copies of the input. The hidden neurons use ReLU, the outputs use the identity, and the weights and biases are integers. With the plant returning the control vector, reaching the last line is the halting test (§3, proof of Theorem 1 and Corollary 1).

The one-hidden-layer construction trades depth for more coordinates and more time. It places the stages side by side and passes intermediate values between them across successive iterations. A clock singles out every seventh step (§3, discussion before Corollary 2 and Figure 5).

## Semi-decidability

For plants supplied by a Büchi automaton accepting precisely the synchronised signed binary representations of their graph, a procedure can halt on exactly the positive instances. It tests successive horizons starting at zero. The initial and target sets in Theorem 2 are rational polyhedra (§4, Definitions 3 and 4 and Theorem 2).

## Sources

- Christian Schilling and Martin Zimmermann, [*The Reachability Problem for Neural-Network Control Systems*](https://link.springer.com/content/pdf/10.1007/978-3-031-73741-1_27.pdf), AISoLA 2023, LNCS 14129 (2025), §3, pp. 458–462 (reduction and depth restrictions); §4, pp. 463–465 (automata and semi-decidability).
- Schilling and Zimmermann, [arXiv:2407.04988v2](https://arxiv.org/pdf/2407.04988v2), 2024, §3, pp. 4–8 and Figure 5, p. 9; §4, Definitions 3 and 4 and Theorem 2, pp. 8–11.
