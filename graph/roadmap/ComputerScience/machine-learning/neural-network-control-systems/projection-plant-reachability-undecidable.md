# NNCS reachability is undecidable even for a projection plant

**Theorem 1.** The reachability problem for neural-network control systems is undecidable already when the plant simply returns the control vector. No algorithm can always halt and correctly answer the following question: given a controller $N:\mathbb R^d\to\mathbb R^d$ and initial and target polyhedra $X_0,T$ in the projection-plant encoding, does some $x\in X_0$ satisfy $N^k(x)\in T$ for some $k\in\mathbb N$, including zero?

The controller has rational weights and biases and uses identity or ReLU activations. The reduction uses only ReLU in hidden layers and only identity activations in the output layer. Theorem 1 concerns the problem with the plant among the data; its proof fixes $P(x,u)=u$. It does not assert undecidability for every fixed plant.

## Depends on

- [NNCS reachability with a projection plant](projection-plant-reachability.md)
- [Neural-network control systems](neural-network-control-systems.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md): undecidability of halting from two zero counters.

## Sources

- Christian Schilling and Martin Zimmermann, [*The Reachability Problem for Neural-Network Control Systems*](https://link.springer.com/content/pdf/10.1007/978-3-031-73741-1_27.pdf), AISoLA 2023, LNCS 14129 (2025), §2, Problem 1, p. 458; §3, Proposition 1 and Theorem 1 with its proof, pp. 459–460 (plant and activations on p. 459).
- Schilling and Zimmermann, [arXiv:2407.04988v2](https://arxiv.org/pdf/2407.04988v2), 2024, §2, Problem 1, p. 4; §3, Proposition 1 and Theorem 1 with its proof, pp. 5–6.
