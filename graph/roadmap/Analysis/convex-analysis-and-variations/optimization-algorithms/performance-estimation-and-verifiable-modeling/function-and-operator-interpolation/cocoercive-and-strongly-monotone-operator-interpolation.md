# Exact interpolation conditions for cocoercive and strongly monotone operators

Finite input-output data $\{(x_i, u_i)\}_{i \in I} \subset H \times H$ are interpolable by a $\beta$-cocoercive operator ($\beta > 0$), a $\mu$-strongly monotone maximally monotone operator ($\mu > 0$), or a shifted-cocoercive operator ($B - \mu I$ is $(L - \mu)^{-1}$-cocoercive) if and only if every pair satisfies the corresponding quadratic inequality.

Let $H$ be a real Hilbert space and let $I$ be a finite nonempty index set.

For **$\beta$-cocoercive operators** ($\beta > 0$), there exists a $\beta$-cocoercive operator $B \colon H \to H$ with $B x_i = u_i$ for all $i \in I$ if and only if

$$
\langle u_i - u_j, x_i - x_j \rangle \ge \beta\|u_i - u_j\|^2 \qquad \forall i, j \in I.
$$

For **$\mu$-strongly monotone maximally monotone operators** ($\mu > 0$), there exists a $\mu$-strongly monotone maximally monotone operator $A \colon H \rightrightarrows H$ with $u_i \in A x_i$ for all $i \in I$ if and only if

$$
\langle u_i - u_j, x_i - x_j \rangle \ge \mu\|x_i - x_j\|^2 \qquad \forall i, j \in I.
$$

For **shifted-cocoercive operators** ($0 \le \mu < L < \infty$, meaning $B - \mu I$ is $\frac{1}{L - \mu}$-cocoercive), finite data $\{(x_i, u_i)\}_{i \in I}$ are interpolable by such an operator $B \colon H \to H$ if and only if

$$
\langle (u_i - u_j) - \mu(x_i - x_j),\, L(x_i - x_j) - (u_i - u_j) \rangle \ge 0 \qquad \forall i, j \in I.
$$

Proof: $B$ is $\beta$-cocoercive on $H$ if and only if $2\beta B - I$ is nonexpansive on $H$, and $\|(2\beta u_i - x_i) - (2\beta u_j - x_j)\|^2 \le \|x_i - x_j\|^2$ rearranges identically to $\langle u_i - u_j, x_i - x_j \rangle \ge \beta\|u_i - u_j\|^2$, so Kirszbraun–Valentine yields the global extension. For the second claim, $A$ is $\mu$-strongly monotone and maximally monotone iff $A - \mu I$ is maximally monotone, reducing to maximal monotone interpolation on $\{(x_i, u_i - \mu x_i)\}_{i \in I}$. For the third claim, applying $\beta$-cocoercive interpolation with $\beta = \frac{1}{L - \mu}$ to the shifted pairs $\{(x_i, u_i - \mu x_i)\}_{i \in I}$ gives the exact necessary and sufficient condition.

## Depends on

- [Monotone and maximally monotone operators](monotone-and-maximally-monotone-operators.md)
- [Exact interpolation conditions for maximally monotone operators](monotone-operator-interpolation-conditions.md)

## Proof depends on

- [Kirszbraun–Valentine extension theorem](kirszbraun-valentine-extension-theorem.md)
- [Exact interpolation conditions for maximally monotone operators](monotone-operator-interpolation-conditions.md)

## Sources

- E. K. Ryu, A. B. Taylor, C. Bergeling, and P. Giselsson, "Operator splitting performance estimation: tight contraction factors and optimal parameter selection," *SIAM Journal on Optimization* 30(3):2251–2271, 2020, Section 2 and Propositions 1–3, [doi:10.1137/19M1304854](https://doi.org/10.1137/19M1304854).
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed., Springer, 2017, Proposition 4.11 and Theorem 21.12, [doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5).
