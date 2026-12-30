# Exact interpolation conditions for firmly nonexpansive and averaged operators

For $\alpha \in (0, 1]$, a finite set $\{(x_i, y_i)\}_{i \in I} \subset H \times H$ is interpolable by an $\alpha$-averaged operator on a real Hilbert space $H$ if and only if every pair $(i, j)$ satisfies $\|y_i - y_j\|^2 - 2(1 - \alpha)\langle y_i - y_j, x_i - x_j \rangle + (1 - 2\alpha)\|x_i - x_j\|^2 \le 0$.

Let $H$ be a real Hilbert space, let $\alpha \in (0, 1]$, and let $I$ be a finite nonempty index set. There exists an $\alpha$-averaged operator $T \colon H \to H$ satisfying $T(x_i) = y_i$ for all $i \in I$ if and only if for every $i, j \in I$,

$$
\|y_i - y_j\|^2 - 2(1 - \alpha)\langle y_i - y_j, x_i - x_j \rangle + (1 - 2\alpha)\|x_i - x_j\|^2 \le 0,
$$

equivalently $\|y_i - y_j\|^2 + \frac{1 - \alpha}{\alpha}\|(x_i - y_i) - (x_j - y_j)\|^2 \le \|x_i - x_j\|^2$. In particular:

- Setting $\alpha = \frac{1}{2}$ gives the exact interpolation condition for **firmly nonexpansive** operators: $\|y_i - y_j\|^2 \le \langle y_i - y_j, x_i - x_j \rangle$ for all $i, j \in I$.
- Setting $\alpha = 1$ gives the exact interpolation condition for **nonexpansive** operators: $\|y_i - y_j\|^2 \le \|x_i - x_j\|^2$ for all $i, j \in I$.

Proof: an operator $T \colon H \to H$ is $\alpha$-averaged iff $N := \frac{1}{\alpha}(T - (1 - \alpha) I)$ is nonexpansive on $H$. Setting $w_i := \frac{1}{\alpha}(y_i - (1 - \alpha) x_i)$, direct expansion gives

$$
\alpha^2\bigl(\|w_i - w_j\|^2 - \|x_i - x_j\|^2\bigr) = \|y_i - y_j\|^2 - 2(1 - \alpha)\langle y_i - y_j, x_i - x_j \rangle + (1 - 2\alpha)\|x_i - x_j\|^2.
$$

Thus the pairwise inequality is equivalent to $\|w_i - w_j\| \le \|x_i - x_j\|$ for all $i, j \in I$, which by the Kirszbraun–Valentine theorem is necessary and sufficient for the existence of a nonexpansive extension $N \colon H \to H$ with $N(x_i) = w_i$, yielding $T := (1 - \alpha)I + \alpha N$.

## Depends on

- [Firmly nonexpansive operators](firmly-nonexpansive-and-averaged-operators/firmly-nonexpansive-operators.md)
- [Averaged operators](firmly-nonexpansive-and-averaged-operators/averaged-operators.md)
- [Kirszbraun–Valentine extension theorem](kirszbraun-valentine-extension-theorem.md)

## Proof depends on

- [Averaged operators](firmly-nonexpansive-and-averaged-operators/averaged-operators.md)
- [Clearing denominators in the averagedness inequality](firmly-nonexpansive-and-averaged-operators/clearing-denominators-in-the-averagedness-inequality.md)
- [Firmly nonexpansive operators are the 1/2-averaged operators](firmly-nonexpansive-and-averaged-operators/firmly-nonexpansive-iff-half-averaged.md)
- [The 1-averaged operators are the nonexpansive operators](firmly-nonexpansive-and-averaged-operators/one-averaged-iff-nonexpansive.md)
- [Kirszbraun–Valentine extension theorem](kirszbraun-valentine-extension-theorem.md)

## Sources

- E. K. Ryu, A. B. Taylor, C. Bergeling, and P. Giselsson, "Operator splitting performance estimation: tight contraction factors and optimal parameter selection," *SIAM Journal on Optimization* 30(3):2251–2271, 2020, Proposition 2, [doi:10.1137/19M1304854](https://doi.org/10.1137/19M1304854).
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed., Springer, 2017, Proposition 4.35 and Theorem 21.12, [doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5).
