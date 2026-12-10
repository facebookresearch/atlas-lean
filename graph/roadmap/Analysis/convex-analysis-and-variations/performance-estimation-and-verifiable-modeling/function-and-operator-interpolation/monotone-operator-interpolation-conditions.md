# Exact interpolation conditions for maximally monotone operators

A finite collection of input-output pairs $\{(x_i, u_i)\}_{i \in I} \subset H \times H$ is contained in the graph of a maximally monotone operator on a real Hilbert space $H$ if and only if $\langle u_i - u_j, x_i - x_j \rangle \ge 0$ for all $i, j \in I$.

Let $H$ be a real Hilbert space and let $I$ be a finite nonempty index set. There exists a maximally monotone operator $A \colon H \rightrightarrows H$ such that $u_i \in A x_i$ for every $i \in I$ if and only if

$$
\langle u_i - u_j, x_i - x_j \rangle \ge 0 \qquad \forall i, j \in I.
$$

Necessity is monotonicity of $A$. For sufficiency, form the transformed points $z_i := x_i + u_i$ and $w_i := x_i - u_i$. The algebraic identity

$$
\|z_i - z_j\|^2 - \|w_i - w_j\|^2 = 4\langle u_i - u_j, x_i - x_j \rangle \ge 0
$$

shows that the correspondence $z_i \mapsto w_i$ is well-defined (if $z_i = z_j$ then $w_i = w_j$) and $1$-Lipschitz on $S := \{z_i : i \in I\}$. By the Kirszbraun–Valentine extension theorem, this map extends to a nonexpansive operator $R \colon H \to H$ on the entire space. By the Minty bijection, $A := \bigl(\frac{1}{2}(I + R)\bigr)^{-1} - I$ is maximally monotone on $H$ and satisfies $(x_i, u_i) \in \operatorname{gra} A$ for every $i \in I$. By contrast, when $\dim H \ge 2$ and $|I| \ge 3$, interpolability by a subdifferential $\partial f$ of a convex function requires strictly stronger cyclic monotonicity.

## Depends on

- [Monotone and maximally monotone operators](monotone-and-maximally-monotone-operators.md)
- [Minty bijection between maximally monotone and firmly nonexpansive operators](minty-bijection-maximal-monotone-and-firmly-nonexpansive.md)

## Proof depends on

- [Kirszbraun–Valentine extension theorem](kirszbraun-valentine-extension-theorem.md)
- [Minty bijection between maximally monotone and firmly nonexpansive operators](minty-bijection-maximal-monotone-and-firmly-nonexpansive.md)

## Sources

- E. K. Ryu, A. B. Taylor, C. Bergeling, and P. Giselsson, "Operator splitting performance estimation: tight contraction factors and optimal parameter selection," *SIAM Journal on Optimization* 30(3):2251–2271, 2020, Proposition 1, [doi:10.1137/19M1304854](https://doi.org/10.1137/19M1304854).
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed., Springer, 2017, Theorem 21.12 and Corollary 21.13, [doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5).
