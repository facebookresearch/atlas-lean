# Decay of the oscillation of weak solutions on shrinking balls

Let $n \ge 1$ and $0 < \lambda \le \Lambda$, and let $A = (a^{ij})$ be measurable on an open ball $B_R(x_0) \subseteq \mathbb{R}^n$ with
$\lambda |\xi|^2 \le \sum_{i,j} a^{ij}(x) \xi_i \xi_j$ and $|a^{ij}(x)| \le \Lambda$ for almost every $x$ and all $\xi \in \mathbb{R}^n$. There are $C > 0$ and $\alpha \in (0, 1)$, which depend only on $n$ and
$\Lambda / \lambda$, such that every bounded [weak solution](../is-weak-solution-on.md)
$u \in H^1(B_R(x_0))$ of $-\operatorname{div}(A \nabla u) = 0$ in $B_R(x_0)$ satisfies

$$
\operatorname*{osc}_{B_r(x_0)} u \le C \Bigl(\frac{r}{R}\Bigr)^{\alpha} \operatorname*{osc}_{B_R(x_0)} u \qquad (0 < r \le R),
$$

where the oscillation is the difference of the essential supremum and the essential infimum.

## Expansion

A good expansion states the step from $R$ to $R/2$, where the oscillation is multiplied by a factor less than $1$, as a page of its own.

## Depends on

- [Weak solution of a divergence-form elliptic equation](../is-weak-solution-on.md)

## Proof depends on

- [Harnack inequality for second-order uniformly elliptic equations](harnack-inequality-for-uniformly-elliptic-operators.md)

## Sources

- The proof is derived here. The result is contained in Theorem 8.22 of D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second
  Order*, Springer, 2001, [doi:10.1007/978-3-642-61798-0](https://doi.org/10.1007/978-3-642-61798-0), Section 8.9, pp. 200–201 (not read; unverified).
