# Uniform error of the grid-weighted Taylor approximation

Let $d,n,N$ be positive integers. Take $f$ in the Sobolev unit ball $F_{n,d}$ on $Q=[0,1]^d$ and the grid cutoffs $\phi_m$ for $m\in G_N=\{0,\ldots,N\}^d$. For a nonnegative integer multi-index $\alpha$ write $|\alpha|=\sum_j\alpha_j$, $\alpha!=\prod_j\alpha_j!$ and $y^\alpha=\prod_j y_j^{\alpha_j}$ for $y\in\mathbb R^d$, with zero powers equal to one.

Using the derivatives of the $C^{n-1}$ representative, set for $m\in G_N$, $|\alpha|<n$ and $x\in Q$

$$
a_{m,\alpha}=\frac{D^\alpha f(m/N)}{\alpha!},\qquad
P_m(x)=\sum_{|\alpha|<n} a_{m,\alpha}(x-m/N)^\alpha,\qquad
f_1(x)=\sum_{m\in G_N}\phi_m(x)P_m(x).
$$

Every coefficient satisfies $|a_{m,\alpha}|\le 1$ for $|\alpha|<n$, and

$$
\max_{x\in Q}|f(x)-f_1(x)|\le\frac{2^d d^n}{n!\,N^n}.
$$

For $0<\varepsilon<1$ the error is at most $\varepsilon/2$ with the grid resolution

$$
N=\left\lceil\left(\frac{2^{d+1}d^n}{n!\,\varepsilon}\right)^{1/n}\right\rceil.
$$

## Depends on

- [Sobolev unit ball for uniform approximation on the cube](sobolev-unit-ball-on-the-cube.md)
- [Grid cutoffs on the cube](grid-cutoffs-on-the-cube.md)
- [Multi-indices of order at most `k`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/multi-indices.md)

## Proof depends on

- [Partition of unity and overlap of the grid cutoffs](grid-partition-of-unity-on-the-cube.md)

## Sources

- D. Yarotsky, *Error bounds for approximations with deep ReLU networks*, [Neural Networks 94 (2017), 103–114](https://doi.org/10.1016/j.neunet.2017.07.002), read as [arXiv:1610.01145v3](https://arxiv.org/abs/1610.01145v3), §3.2, proof of Theorem 1, (8)–(12) and the estimate before (10), pp. 10–11.
