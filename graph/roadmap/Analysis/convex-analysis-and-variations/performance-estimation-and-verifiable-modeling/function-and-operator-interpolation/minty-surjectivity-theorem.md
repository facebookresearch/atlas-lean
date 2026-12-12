# Minty's surjectivity theorem

A monotone operator $A \colon H \rightrightarrows H$ on a real Hilbert space $H$ is maximally monotone if and only if $\operatorname{ran}(I + \gamma A) = H$ for some (equivalently every) scalar $\gamma > 0$.

Let $H$ be a real Hilbert space and let $A \colon H \rightrightarrows H$ be a monotone operator. Then the following three conditions are equivalent:

1. $A$ is maximally monotone.
2. There exists $\gamma > 0$ such that $\operatorname{ran}(I + \gamma A) = H$, meaning that for every $z \in H$ there exists $(x, u) \in \operatorname{gra} A$ with $x + \gamma u = z$.
3. For every $\gamma > 0$, $\operatorname{ran}(I + \gamma A) = H$.

Whenever $A$ is monotone and $\gamma > 0$, the equation $x + \gamma u = z$ has at most one solution $(x, u) \in \operatorname{gra} A$ because if $x_1 + \gamma u_1 = x_2 + \gamma u_2$, then

$$
\|x_1 - x_2\|^2 + \gamma \langle u_1 - u_2, x_1 - x_2 \rangle = 0,
$$

forcing $x_1 = x_2$ and hence $u_1 = u_2$. The forward direction $(1) \Rightarrow (3)$ uses the Debrunner–Flor lemma or Kirszbraun–Valentine extension applied to the Cayley transform of $\gamma A$ (in finite dimensions it can also be proved via Brouwer's fixed-point theorem or Moreau's proximal theorem for subdifferentials). The converse $(2) \Rightarrow (1)$ is elementary: if $(x, u)$ is monotonically related to $\operatorname{gra} A$, write $x + \gamma u = y + \gamma v$ for some $(y, v) \in \operatorname{gra} A$; monotonicity gives $\|x - y\|^2 = -\gamma \langle u - v, x - y \rangle \le 0$, so $(x, u) = (y, v) \in \operatorname{gra} A$.

## Depends on

- [Monotone and maximally monotone operators](monotone-and-maximally-monotone-operators.md)

## Proof depends on

- [Monotone and maximally monotone operators](monotone-and-maximally-monotone-operators.md)
- [Kirszbraun–Valentine extension theorem](kirszbraun-valentine-extension-theorem.md)

## Sources

- G. J. Minty, "Monotone (nonlinear) operators in Hilbert space," *Duke Mathematical Journal* 29(3):341–346, 1962, Theorem 1, [doi:10.1215/S0012-7094-62-02933-2](https://doi.org/10.1215/S0012-7094-62-02933-2).
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed., Springer, 2017, Theorem 21.1, [doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5).
