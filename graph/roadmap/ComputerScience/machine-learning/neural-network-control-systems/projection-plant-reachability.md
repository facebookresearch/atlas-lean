# NNCS reachability with a projection plant

Consider a neural-network control system with state $x\in\mathbb R^d$ and control $u\in\mathbb R^c$. In one discrete step the controller computes $u=N(x)$ and the plant returns the next state $P(x,u)$. Here $c=d$ and the plant is fixed to $P(x,u)=u$. Thus the controller's output becomes the next input, with no plant description to encode.

The input consists of a feedforward controller $N:\mathbb R^d\to\mathbb R^d$ and two rationally specified H-polyhedra $X_0,T\subseteq\mathbb R^d$. The controller uses a finite, nonempty sequence of layers. Each neuron applies either the identity or ReLU to an affine form with rational weights and bias. The forward pass ends at the output layer; all preceding layers are hidden. The question is whether

$$
\exists x_0\in X_0\;\exists k\in\mathbb N,\qquad N^k(x_0)\in T.
$$

Here $N^0$ is the identity. An initial state in the target therefore suffices, and an empty initial or target set gives a negative answer. Neither an initial point nor a time bound is required as a witness in the input.

**Encoding convention for these pages.** The paper specifies the data, not a bit layout. Use the self-delimiting binary code of a natural number for each count, dimension, index and unsigned integer. Write a rational as a sign bit ($1$ for negative), the numerator's magnitude and a positive denominator in lowest terms, with positive sign for zero. Concatenate the following fields:

1. The dimension $d$, the layer count and the output widths of the layers in order, ending in $d$. Dimensions and widths may be zero by convention.
2. For each layer in order and each neuron in output order, an activation bit ($0$ for identity, $1$ for ReLU), the weights in input order and the bias. The first layer takes $d$ inputs; each later layer takes the preceding width.
3. For $X_0$ and then $T$, a row count followed by that many rows $(a_1,\ldots,a_d,b)$ of rationals imposing $a\cdot x\le b$. No rows means all of $\mathbb R^d$.

For the restrictions to a singleton and a coordinate test, replace field 3 by the $d$ rational coordinates of the initial point, a coordinate index $1\le j\le d$ and a natural number $v$ for the target $x_j=v$. Both $k$ and $v$ may be zero. A restricted problem requires $d\ge 1$ so that $j$ exists. Each version rejects malformed strings, including leftover bits and violations of its restrictions.

## Depends on

- [Neural-network control systems](neural-network-control-systems.md)
- [Feedforward network](../supervised-learning/backpropagation/net.md)
- [The forward pass](../supervised-learning/backpropagation/forward.md)
- [Rectified linear unit](../neural-networks/iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [H-polyhedron](../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/h-polyhedron.md)
- [Rational polyhedron](../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/is-rational-polyhedron.md)
- [Decision problems](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [Self-delimiting binary code of a natural number](../../../TheoryOfComputation/complexity-classes/weisfeiler-leman-complexity/self-delimiting-binary-code.md)

## Proof depends on

None.

## Sources

- Christian Schilling and Martin Zimmermann, [*The Reachability Problem for Neural-Network Control Systems*](https://link.springer.com/content/pdf/10.1007/978-3-031-73741-1_27.pdf), AISoLA 2023, LNCS 14129 (2025), §2, Definitions 1 and 2 and Problem 1, pp. 457–458 (model and reachability); §3, proof of Theorem 1, p. 459 (plant), Corollaries 1 and 2, pp. 460–461 (restricted inputs); §4, proof of Theorem 2, p. 465 (time zero).
- Schilling and Zimmermann, [arXiv:2407.04988v2](https://arxiv.org/pdf/2407.04988v2), 2024, §2, Definitions 1 and 2 and Problem 1, pp. 3–4; §3, proof of Theorem 1, p. 5, and Corollaries 1 and 2, pp. 6 and 8; §4, proof of Theorem 2, p. 11.
