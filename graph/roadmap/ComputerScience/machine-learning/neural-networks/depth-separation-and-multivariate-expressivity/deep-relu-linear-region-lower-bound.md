# Exponential-in-depth lower bound on ReLU linear regions

A ReLU network on $\mathbb{R}^{n_0}$ with $L$ hidden layers of widths $n_\ell \ge n_0$ can realize at least $\prod_{\ell < L} \lfloor n_\ell / n_0 \rfloor^{n_0} \sum_{j \le n_0} \binom{n_L}{j}$ linear regions, which grows exponentially in depth when every width is at least $2 n_0$.

Let $n_0 \ge 1$ and $L \ge 1$ be integers, and let $n_1, \dots, n_L$ be hidden layer widths satisfying $n_\ell \ge n_0$ for every $\ell \in \{1, \dots, L\}$. Then there exists a choice of weight matrices and bias vectors for a feedforward ReLU network $N : \mathbb{R}^{n_0} \to \mathbb{R}$ with $L$ hidden layers of widths $n_1, \dots, n_L$ whose number of maximal linear regions $R(N)$ satisfies

$$
R(N) \ge \left( \prod_{\ell=1}^{L-1} \left\lfloor \frac{n_\ell}{n_0} \right\rfloor^{n_0} \right) \sum_{j=0}^{n_0} \binom{n_L}{j},
$$

where the empty product for $L = 1$ equals $1$.

When $n_1 = \dots = n_L = n \ge 2 n_0$, the lower bound is $\lfloor n / n_0 \rfloor^{(L-1) n_0} \sum_{j=0}^{n_0} \binom{n}{j} \ge 2^{(L-1) n_0}$, exponential in depth; if moreover $n_0$ divides $n$, it equals $(n / n_0)^{(L-1) n_0} \sum_{j=0}^{n_0} \binom{n}{j}$. By contrast a single-hidden-layer ReLU network of width $m$ has at most $\sum_{j=0}^{n_0} \binom{m}{j} = O(m^{n_0})$ regions. Each intermediate layer $\ell < L$ constructs $n_0$ independent coordinatewise sawtooth foldings of $\lfloor n_\ell / n_0 \rfloor$ pieces that map $\lfloor n_\ell / n_0 \rfloor^{n_0}$ disjoint subcubes onto a common hypercube, where the final layer places $n_L$ hyperplanes in general position.

## Remarks

- Montúfar et al., Corollary 6, as printed: for width $n \ge n_0$, a deep rectifier network with $L$ hidden layers can compute $\Omega\bigl((n/n_0)^{(L-1) n_0} n^{n_0}\bigr)$ linear regions. The page assumes $n_0$ divides $n$ for the exact form above.

## Depends on

- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [Upper bound on linear regions of deep ReLU networks](deep-relu-linear-region-upper-bound.md)

## Proof depends on

- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [The tent network computes the iterated tent map](../iterated-tent-map-as-a-feedforward-relu-network/tent-net-forward.md)
- [Upper bound on linear regions of deep ReLU networks](deep-relu-linear-region-upper-bound.md)

## Sources

- G. Montúfar, R. Pascanu, K. Cho, and Y. Bengio, *On the number of linear regions of deep neural networks*, Advances in Neural Information Processing Systems 27 (NeurIPS 2014), Theorem 5 and Corollary 6 (proceedings numbering). <https://proceedings.neurips.cc/paper_files/paper/2014/hash/fa6f2a469cc4d61a92d96e74617c3d2a-Abstract.html>
