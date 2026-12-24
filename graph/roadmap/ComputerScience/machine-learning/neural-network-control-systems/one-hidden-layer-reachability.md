# NNCS reachability with one hidden layer

The restriction in Corollary 2 fixes the plant $P(x,u)=u$ but allows the common state and control dimension $d\ge 1$ to vary with the input. The controller $N:\mathbb R^d\to\mathbb R^d$ has exactly one hidden layer of arbitrary width, integer weights, rational biases and identity or ReLU activations. The other inputs are a single initial point $s\in\mathbb Q^d$, a coordinate $1\le j\le d$ and a constant $v\in\mathbb N$, using the singleton and coordinate encoding.

The decision problem asks whether the trajectory reaches the hyperplane $x_j=v$, that is, whether $(N^k(s))_j=v$ for some $k\in\mathbb N$, including zero. No condition is imposed on the other coordinates.

## Depends on

- [NNCS reachability with a projection plant](projection-plant-reachability.md)

## Proof depends on

None.

## Sources

- Christian Schilling and Martin Zimmermann, [*The Reachability Problem for Neural-Network Control Systems*](https://link.springer.com/content/pdf/10.1007/978-3-031-73741-1_27.pdf), AISoLA 2023, LNCS 14129 (2025), §2, Definition 1 and Problem 1, pp. 457–458 (neurons and reachability); §3, proof of Theorem 1, p. 459 (plant), discussion before Corollary 2 and Corollary 2, p. 461 (variable dimension, depth, weights and sets).
- Schilling and Zimmermann, [arXiv:2407.04988v2](https://arxiv.org/pdf/2407.04988v2), 2024, §2, Definition 1 and Problem 1, pp. 3–4; §3, proof of Theorem 1, p. 5, discussion on p. 7 and Corollary 2, p. 8.
