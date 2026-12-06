# Nondivergence-form second-order uniformly elliptic operator

A nondivergence-form linear second-order operator acts on twice-differentiable functions with a uniformly positive-definite symmetric principal symbol matrix.

Let $U \subseteq \mathbb{R}^n$ be an open set. Given real-valued functions $a^{ij}, b^i, c : U \to \mathbb{R}$ ($1 \le i, j \le n$) with $a^{ij} = a^{ji}$, the nondivergence-form operator $L$ acts on $u \in C^2(U)$ by

$$
(Lu)(x) = -\sum_{i,j=1}^n a^{ij}(x) u_{x_i x_j}(x) + \sum_{i=1}^n b^i(x) u_{x_i}(x) + c(x) u(x).
$$

The operator $L$ is uniformly elliptic on $U$ with ellipticity constant $\theta > 0$ if

$$
\sum_{i,j=1}^n a^{ij}(x) \xi_i \xi_j \ge \theta |\xi|^2 \qquad \text{for all } x \in U \text{ and all } \xi \in \mathbb{R}^n.
$$

With this sign convention, $L = -\Delta$ when $a^{ij} = \delta^{ij}$ and $b^i = c = 0$, so $Lu \le 0$ corresponds to subharmonicity ($\Delta u \ge 0$).

## Depends on

None.

## Proof depends on

None.

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 6.1.1, pp. 312–313.
- [D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001](https://doi.org/10.1007/978-3-642-61798-0), Section 3.1, p. 31.
