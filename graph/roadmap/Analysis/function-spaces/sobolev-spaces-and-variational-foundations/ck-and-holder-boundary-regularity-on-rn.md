# C^k and C^{k,α} boundary regularity of open sets in ℝⁿ

Let $n \ge 2$, let $k \ge 1$ be an integer (or $k = \infty$), and let $0 < \alpha \le 1$. An open set $U \subseteq \mathbb{R}^n$ has a $C^k$ boundary (respectively a $C^{k,\alpha}$ boundary) if for every point $x^0 \in \partial U$ there exist a radius $r > 0$, an orthogonal coordinate system on $\mathbb{R}^n$ centered at $x^0$ with coordinates $x = (x', x_n) \in \mathbb{R}^{n-1} \times \mathbb{R}$, and a function $\gamma : \mathbb{R}^{n-1} \to \mathbb{R}$ of class $C^k$ (respectively $C^{k,\alpha}$), where $C^{k,\alpha}$ for finite $k$ is the Hölder space of the linked prerequisite and $C^{\infty,\alpha}$ means $C^\infty$, with $\gamma(0) = 0$ such that

$$
U \cap B(x^0, r) = \bigl\{ x \in B(x^0, r) : x_n > \gamma(x') \bigr\}.
$$

## Expansion

Statement prerequisites:

- [Hölder space $C^{r,\alpha}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-holder.md)

Proof prerequisites:

- [Hölder space $C^{r,\alpha}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-holder.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Appendix C.1, pp. 705–706.
- [D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001](https://doi.org/10.1007/978-3-642-61798-0), Section 6.2, pp. 94–95.
