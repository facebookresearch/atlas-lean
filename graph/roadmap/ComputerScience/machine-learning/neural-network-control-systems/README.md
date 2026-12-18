# Neural-network control systems

A controller maps the current state to a control vector. A plant uses both to compute the next state. Can an algorithm determine whether this loop ever reaches a given target?

- [Neural-network control systems](neural-network-control-systems.md)
- [NNCS reachability with a projection plant](projection-plant-reachability.md)
- [NNCS reachability in three dimensions with six hidden layers](six-hidden-layer-reachability.md)
- [NNCS reachability with one hidden layer](one-hidden-layer-reachability.md)
- [Undecidability questions for projection-plant reachability](projection-plant-reachability-undecidable.md)
- [Safe-by-design models and runtime assurance](safe-models-and-runtime-assurance/README.md)

## Two different restrictions

Schilling and Zimmermann consider a network with ReLU hidden neurons and identity activations at the output. Their proposed simulation stores a program line and two counters in three coordinates. Its instructions allow jumps only when a counter is zero (§3, pp. 458–460). The six-hidden-layer problem fixes this dimension. The one-hidden-layer problem instead allows more coordinates; the construction uses them for intermediate values and a clock (§3, pp. 460–462).

## Semi-decidability

For plants supplied by a Büchi automaton accepting precisely the synchronised signed binary representations of their graph, a procedure can halt on exactly the positive instances. It tests successive horizons starting at zero. The initial and target sets in Theorem 2 are rational polyhedra (§4, Definitions 3 and 4 and Theorem 2).

## Sources

- Christian Schilling and Martin Zimmermann, [*The Reachability Problem for Neural-Network Control Systems*](https://link.springer.com/content/pdf/10.1007/978-3-031-73741-1_27.pdf), AISoLA 2023, LNCS 14129 (2025), §3, pp. 458–462 (reduction and depth restrictions); §4, pp. 463–465 (automata and semi-decidability).
- Schilling and Zimmermann, [arXiv:2407.04988v2](https://arxiv.org/pdf/2407.04988v2), 2024, §3, pp. 4–8 and Figure 5, p. 9; §4, Definitions 3 and 4 and Theorem 2, pp. 8–11.
