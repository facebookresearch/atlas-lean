# Max-pooling network for XOR detection

Let $k,d\ge 1$ be integers. Write an input in $\mathbb R^{2d}$ as $d$ consecutive patches $x_j\in\mathbb R^2$. The rows of $W\in\mathbb R^{2k\times 2}$ are the filters $w^{(1)},\ldots,w^{(k)}$ followed by $u^{(1)},\ldots,u^{(k)}$. Each filter acts on every patch. The network takes the largest [ReLU](../neural-networks/iterated-tent-map-as-a-feedforward-relu-network/relu.md) response of each filter across the patches, then adds the first $k$ pooled responses and subtracts the last $k$:

$$
N_W(x)=\sum_{i=1}^k \left[
\max_{1\le j\le d}\operatorname{ReLU}(w^{(i)}\cdot x_j)
-\max_{1\le j\le d}\operatorname{ReLU}(u^{(i)}\cdot x_j)
\right].
$$

The output weights are fixed. The classifier predicts $\operatorname{sign}(N_W(x))$.

## Depends on

- [Rectified linear unit](../neural-networks/iterated-tent-map-as-a-feedforward-relu-network/relu.md)

## Proof depends on

None.

## Sources

- A. Brutzkus and A. Globerson, [*Why do Larger Models Generalize Better? A Theoretical Perspective via the XOR Problem*](https://proceedings.mlr.press/v97/brutzkus19b/brutzkus19b.pdf), ICML 2019, PMLR 97, §3.1 (filter notation) and §4, equation (2) and the learning setup.
