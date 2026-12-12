# Kanter-Sompolinsky error-free associative recall with the pseudo-inverse rule

With the projection (pseudo-inverse) learning rule an associative memory stores up to $N$ linearly independent patterns as exact fixed points; removing self-couplings keeps them attractors with nonzero basins up to load one, versus one half with self-couplings.

Let $\xi^1, \dots, \xi^p \in \{-1, 1\}^N$ be random patterns with $p = \alpha N$, $0 < \alpha < 1$, overlap matrix $C_{\mu\nu} = N^{-1} \langle \xi^\mu, \xi^\nu \rangle$ (invertible with probability tending to one) and couplings $J = N^{-1} \Xi C^{-1} \Xi^\top$ with $\Xi = (\xi^1 \cdots \xi^p)$; let $\tilde J$ be $J$ with its diagonal set to zero, and consider zero-temperature dynamics $s_i \mapsto \operatorname{sgn}(\sum_j J_{ij} s_j)$.

**Theorem (Kanter and Sompolinsky, 1987).** Under the hypotheses above, every pattern satisfies $J \xi^\mu = \xi^\mu$ and is a fixed point; in the mean-field theory of retrieval, the patterns are attractors with basins of nonzero radius for

$$
\alpha < \tfrac{1}{2} \ \text{with couplings } J, \qquad \alpha < 1 \ \text{with couplings } \tilde J ,
$$

the basin radius with $\tilde J$ decreasing to zero as $\alpha \to 1$; the self-couplings $J_{ii} = \alpha + o(1)$ stabilize spurious states and shrink the basins.

## Depends on

None.

## Proof depends on

- [Binary Hopfield associative memory network and Lyapunov energy](../../hopfield-networks/hopfield-energy-and-capacity/binary-hopfield-network-and-energy.md)
- [Amit–Gutfreund–Sompolinsky thermodynamic storage capacity of the Hopfield network](../../hopfield-networks/hopfield-energy-and-capacity/amit-gutfreund-sompolinsky-hopfield-capacity.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Projection rule and exact stability of the stored patterns.
2. Mean-field equations for retrieval with and without diagonal couplings.
3. Basin sizes as functions of alpha and the critical loads one half and one.

## Sources

- [I. Kanter and H. Sompolinsky, *Associative recall of memory without errors*, Phys. Rev. A 35 (1987), 380-392](https://doi.org/10.1103/PhysRevA.35.380)
