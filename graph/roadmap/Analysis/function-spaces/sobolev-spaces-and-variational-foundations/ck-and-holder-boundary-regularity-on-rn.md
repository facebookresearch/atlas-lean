# C^k and C^{k,α} boundary regularity of open sets in ℝⁿ

An open subset $U \subseteq \mathbb{R}^n$ has $C^k$ (or $C^{k,\alpha}$) boundary if near every boundary point, after a rigid rotation and translation, $U$ lies locally on one side of the graph of a $C^k$ (or $C^{k,\alpha}$) function.

Let $n \ge 2$, let $k \ge 1$ be an integer (or $k = \infty$), and let $0 < \alpha \le 1$. An open set $U \subseteq \mathbb{R}^n$ has a $C^k$ boundary (respectively a $C^{k,\alpha}$ boundary) if for every point $x^0 \in \partial U$ there exist a radius $r > 0$, an orthogonal coordinate system on $\mathbb{R}^n$ centered at $x^0$ with coordinates $x = (x', x_n) \in \mathbb{R}^{n-1} \times \mathbb{R}$, and a function $\gamma : \mathbb{R}^{n-1} \to \mathbb{R}$ of class $C^k$ (respectively $C^{k,\alpha}$) such that

$$
U \cap B(x^0, r) = \bigl\{ x \in B(x^0, r) : x_n > \gamma(x') \bigr\}.
$$

## Expansion

Statement prerequisites:

- [Hölder space $C^{r,\alpha}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-holder.md)

Proof prerequisites:

- [Hölder space $C^{r,\alpha}(\mathbb{R}^n)$](../sobolev-embedding-theorem/mem-holder.md)

## Remarks

The source's claims beyond the statement above. Equivalently, there is a local $C^k$ (or $C^{k,\alpha}$) diffeomorphism straightening $\partial U \cap B(x^0, r)$ onto a piece of the hyperplane $\{y_n = 0\}$ and mapping $U \cap B(x^0, r)$ into $\{y_n > 0\}$.

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Appendix C.1, pp. 705–706.
- [D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001](https://doi.org/10.1007/978-3-642-61798-0), Section 6.2, pp. 94–95.
