# Local boundedness of weak solutions of elliptic equations

Let $n \ge 1$ and $0 < \lambda \le \Lambda$, let $B_R(x_0) \subseteq \mathbb{R}^n$ be an open ball, and let $A = (a^{ij})$ be measurable with
$\lambda |\xi|^2 \le \sum_{i,j} a^{ij}(x) \xi_i \xi_j$ and $|a^{ij}(x)| \le \Lambda$ for almost every $x \in B_R(x_0)$ and all $\xi \in \mathbb{R}^n$. If $u \in H^1(B_R(x_0))$ is a
[weak solution](../is-weak-solution-on.md) of $-\operatorname{div}(A \nabla u) = 0$ in $B_R(x_0)$,
then

$$
\operatorname*{ess\,sup}_{B_{R/2}(x_0)} |u| \le C R^{-n/2} \|u\|_{L^2(B_R(x_0))} ,
$$

where $C$ depends only on $n$ and $\Lambda / \lambda$.

## Expansion

A good expansion adds a page for the energy inequality for the truncations $(u - k)^+$, and one for the recursive inequality $Y_{j+1} \le D b^j Y_j^{1 + \varepsilon}$, which
forces $Y_j \to 0$ if $Y_0$ is small.

## Depends on

- [Weak solution of a divergence-form elliptic equation](../is-weak-solution-on.md)
- [Sobolev space $H^1(U)$](../mem-h1-on.md)

## Proof depends on

- [Sobolev space $H^1_0(U)$](../mem-h10-on.md)
- [Gagliardo–Nirenberg–Sobolev inequality on Euclidean space](../../../../function-spaces/sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-sobolev-inequality-rn.md)

## Sources

- The proof is derived here. A more general result is Theorem 8.17 of D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second
  Order*, Springer, 2001, [doi:10.1007/978-3-642-61798-0](https://doi.org/10.1007/978-3-642-61798-0), Section 8.6, pp. 194–196 (not read; unverified).
