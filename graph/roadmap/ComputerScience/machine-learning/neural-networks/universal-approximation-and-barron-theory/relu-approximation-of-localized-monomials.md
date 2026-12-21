# Chained ReLU approximation of localized monomials

Fix positive integers $d,n,N$, a grid index $m\in\{0,\ldots,N\}^d$ and a multi-index $\alpha$ of nonnegative integers with $|\alpha|=\sum_{j=1}^d\alpha_j<n$. On $Q=[0,1]^d$ let $\phi_m$ be the grid cutoff of resolution $N$. The localized monomial is

$$
h_{m,\alpha}(x)=\phi_m(x)\prod_{j=1}^d(x_j-m_j/N)^{\alpha_j},
$$

with zero powers equal to one. For $0<\delta<1$ there is a feedforward ReLU network with $d$ inputs whose output $H_{m,\alpha}$ satisfies

$$
\max_{x\in Q}|H_{m,\alpha}(x)-h_{m,\alpha}(x)|\le(d+n)\delta,
\qquad H_{m,\alpha}(x)=0\quad(x\in Q\setminus\operatorname{supp}\phi_m).
$$

Here the support is the closure in $Q$ of the nonzero set. The output has the form of a right-associated product: the factors are first the $d$ factors of $\phi_m$, then $\alpha_j$ copies of $x_j-m_j/N$ for each $j$. Each binary operation is an approximate multiplier of accuracy $\delta$ on $[-(d+n),d+n]^2$ that returns zero if either argument is zero. A product of one factor denotes that factor.

As $\delta$ decreases to zero, the depth, weight count and computation unit count are each $O(\ln(1/\delta))$, with constants depending only on $d,n$.

## Depends on

- [Yarotsky's feedforward ReLU architectures](yarotsky-relu-architecture.md)
- [Grid cutoffs on the cube](grid-cutoffs-on-the-cube.md)
- [Multi-indices of order at most `k`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/multi-indices.md)

## Proof depends on

- [Partition of unity and overlap of the grid cutoffs](grid-partition-of-unity-on-the-cube.md)
- [Deep ReLU approximation of squaring and multiplication](relu-squaring-and-multiplication-approximation.md)

## Sources

- D. Yarotsky, *Error bounds for approximations with deep ReLU networks*, [Neural Networks 94 (2017), 103–114](https://doi.org/10.1016/j.neunet.2017.07.002), read as [arXiv:1610.01145v3](https://arxiv.org/abs/1610.01145v3), §3.1, Proposition 3, p. 8, and §3.2, proof of Theorem 1, (13)–(16), pp. 11–12.
