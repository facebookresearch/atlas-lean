# Yarotsky's deep ReLU approximation of Sobolev functions

Every function in the unit ball of the Sobolev space $W^{n,\infty}([0,1]^d)$ can be approximated to uniform error $\varepsilon \in (0,1)$ by a deep ReLU network of depth $O(\log(1/\varepsilon))$ and $O(\varepsilon^{-d/n}\log(1/\varepsilon))$ weights.

Let $d \ge 1$ and $n \ge 1$ be integers, and let $F_{n, d}$ denote the closed unit ball of the Sobolev space $W^{n, \infty}([0, 1]^d)$, consisting of functions $f$ on $[0, 1]^d$ whose weak partial derivatives up to order $n$ satisfy

$$
\max_{\mathbf{k} : |\mathbf{k}| \le n} \operatorname*{ess\,sup}_{x \in [0, 1]^d} |D^{\mathbf{k}} f(x)| \le 1.
$$

Then there exists a constant $c(d, n) > 0$, depending only on $d$ and $n$, such that for every $\varepsilon \in (0, 1)$ there is a feedforward ReLU network architecture with:

- depth at most $c(d, n)(\ln(1/\varepsilon) + 1)$, and
- at most $c(d, n) \varepsilon^{-d/n}(\ln(1/\varepsilon) + 1)$ nonzero weights and computation units,

capable of approximating every $f \in F_{n, d}$ to uniform error at most $\varepsilon$ on $[0, 1]^d$ by suitable choice of weights.

## Depends on

- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [Deep ReLU sawtooth approximation of squaring](deep-relu-sawtooth-approximation-of-squaring.md)
- [Deep ReLU approximation of multiplication](deep-relu-approximation-of-multiplication.md)

## Proof depends on

- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [Deep ReLU sawtooth approximation of squaring](deep-relu-sawtooth-approximation-of-squaring.md)
- [Deep ReLU approximation of multiplication](deep-relu-approximation-of-multiplication.md)

## Expansion

A complete expansion breaks Yarotsky's construction into four reusable pieces:

1. **Hat-function partition of unity on $[0,1]^d$.** For grid resolution $N \ge 1$, define coordinatewise piecewise-linear tent functions $\phi_{\mathbf{m}}(x) = \prod_{k=1}^d \psi(3 N x_k - 3 m_k)$ supported on local cubes around $\mathbf{m}/N$ and verify $\sum_{\mathbf{m}} \phi_{\mathbf{m}}(x) = 1$ on $[0,1]^d$.
2. **Local Taylor polynomial error in $W^{n,\infty}$.** Show via the Bramble–Hilbert / Taylor remainder estimate that replacing $f$ by $f_1(x) = \sum_{\mathbf{m}} \phi_{\mathbf{m}}(x) P_{\mathbf{m}}(x)$, where $P_{\mathbf{m}}$ is the degree-$(n-1)$ Taylor polynomial of $f$ at $\mathbf{m}/N$, yields uniform error at most $C(d,n) N^{-n}$.
3. **Iterated ReLU multiplication network.** Chain the binary approximate multiplication network $\tilde{\times}_{M,\delta}$ into a binary tree of depth $O(\log(d+n))$ to approximate each product $\phi_{\mathbf{m}}(x) (x - \mathbf{m}/N)^{\mathbf{k}}$ within $\delta$.
4. **Budget trade-off.** Choose $N = \Theta(\varepsilon^{-1/n})$ and $\delta = \Theta(\varepsilon / (d+n)^n)$ to balance Taylor error and network multiplication error and count total depth and weights.

## Sources

- D. Yarotsky, *Error bounds for approximations with deep ReLU networks*, Neural Networks 94 (2017), 103–114, Theorem 1. <https://doi.org/10.1016/j.neunet.2017.07.002>
