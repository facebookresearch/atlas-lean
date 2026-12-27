# Yarotsky's feedforward ReLU architectures

For an integer $d \ge 1$, an architecture specifies a finite sequence of layers of finitely many units and the connections between them, leaving the real weights unspecified. The first layer supplies the $d$ real input coordinates and the last consists of a single output unit. Each hidden unit and the output unit can receive values from any earlier layers, not just the immediately preceding one.

If a unit has $r$ incoming connections carrying values $z_1,\ldots,z_r$, it forms the affine expression

$$
s=b+\sum_{j=1}^r w_j z_j,
$$

with a bias $b$ and a weight $w_j$ for each connection. A hidden unit returns $\max(0,s)$, whereas the output unit returns $s$.

Depth counts all layers, including input and output. The computation units are the hidden units and the output unit. The weight count is the number of connections plus the number of computation units, irrespective of the values assigned.

## Depends on

- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)

## Sources

- D. Yarotsky, *Error bounds for approximations with deep ReLU networks*, [Neural Networks 94 (2017), 103–114](https://doi.org/10.1016/j.neunet.2017.07.002), read as [arXiv:1610.01145v3](https://arxiv.org/abs/1610.01145v3), §2, Figure 1 and (1), pp. 4–5, and §3.2 before Theorem 1, p. 9.
