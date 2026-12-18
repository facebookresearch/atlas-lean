# Undecidability questions for projection-plant reachability

For a plant $P(x,u)=u$, each step sends the current state $x$ to the controller output $N(x)$. Can one algorithm decide, for every encoded controller $N$ and every input pair of polyhedra $X_0,T$, whether there exist $x\in X_0$ and $k\in\mathbb N$ with $N^k(x)\in T$? Time zero counts. Schilling and Zimmermann use this plant in the argument for Theorem 1. Corollaries 1 and 2 impose different restrictions on the controller and the two sets.

## Depends on

- [NNCS reachability with a projection plant](projection-plant-reachability.md)
- [NNCS reachability in three dimensions with six hidden layers](six-hidden-layer-reachability.md)
- [NNCS reachability with one hidden layer](one-hidden-layer-reachability.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Reaching the origin under a fixed saturated linear map is undecidable](../../../Dynamics/low-dimensional-dynamics/reachability-problems-for-piecewise-maps/origin-reachability-for-saturated-linear-maps.md): starting problem for the proposed alternative route to Theorem 1 and Corollary 2 only.

## Expansion

- Theorem 1 asserts undecidability. For the projection plant, supply a verified reduction from saturated origin reachability to the encoded ReLU problem, preserving the rational starting point and allowing zero iterations. The source of the starting problem does not give this reduction.
- Corollary 2 asserts undecidability with one hidden layer. Verify that the reduction uses integer weights and detects the origin with one output equality, including for an initially zero vector. This is separate from the clock in Figure 5: the displayed target before Corollary 2 tests both the original target and the clock phase.
- Corollary 1 asserts the same for dimension three and six hidden layers. Supply an independent reduction meeting both bounds. In §3, increments and truncated decrements advance to the next line, and a jump can be taken only on a zero test. A universality theorem for machines with other jumps does not justify Proposition 1 for these instructions. Neither a repair to an instruction gadget nor the clock test addresses this premise.

## Sources

- Christian Schilling and Martin Zimmermann, [*The Reachability Problem for Neural-Network Control Systems*](https://link.springer.com/content/pdf/10.1007/978-3-031-73741-1_27.pdf), AISoLA 2023, LNCS 14129 (2025), §2, Problem 1, p. 458; §3, pp. 458–459 (instructions, Proposition 1 and Theorem 1), pp. 460–462 (Corollaries 1 and 2, target and Figure 5).
- Schilling and Zimmermann, [arXiv:2407.04988v2](https://arxiv.org/pdf/2407.04988v2), 2024, §2, Problem 1, p. 4; §3, pp. 4–5 (instructions, Proposition 1 and Theorem 1), pp. 6–8 (corollaries and target), Figure 5, p. 9.
- Bjorn Poonen, [*Undecidable problems: a sampler*](https://arxiv.org/pdf/1204.0299v2), arXiv:1204.0299v2 (2014), §9, equation (2), p. 16, and §10.1, p. 17 (saturation and the fixed integer matrix problem only).
