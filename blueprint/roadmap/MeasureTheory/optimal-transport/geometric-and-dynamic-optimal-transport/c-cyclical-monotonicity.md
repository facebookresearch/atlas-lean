# $c$-cyclical monotonicity of transport plan supports

A subset $\Gamma \subseteq X \times Y$ is $c$-cyclically monotone if no finite cyclic permutation of targets reduces the sum of transport costs, providing the geometric optimality condition for supports of Kantorovich transport plans.

Let $X$ and $Y$ be nonempty sets and let $c : X \times Y \to \mathbb{R}$ be a cost function. A subset $\Gamma \subseteq X \times Y$ is **$c$-cyclically monotone** if for every integer $N \ge 1$, every $N$-tuple of pairs $(x_1, y_1), \dots, (x_N, y_N) \in \Gamma$, and every permutation $\sigma$ of $\{1, \dots, N\}$ (equivalently, for the single cyclic shift $y_{N+1} := y_1$),

$$
\sum_{i=1}^N c(x_i, y_i) \le \sum_{i=1}^N c\bigl(x_i, y_{\sigma(i)}\bigr).
$$

For $X = Y = \mathbb{R}^d$ and quadratic cost $c(x, y) = \frac{1}{2}|x - y|^2$, expanding $|x_i - y_i|^2$ cancels $\sum_i |x_i|^2$ and $\sum_i |y_i|^2$ on both sides, so $\Gamma$ is $c$-cyclically monotone if and only if $\sum_{i=1}^N \langle y_i, x_{i+1} - x_i \rangle \le 0$ ($x_{N+1} := x_1$), which is Rockafellar's classical cyclical monotonicity characterizing subdifferentials of convex functions.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Villani, [*Optimal Transport: Old and New*](https://doi.org/10.1007/978-3-540-71050-9), Springer, 2009: Chapter 5, Definition 5.1.
- F. Santambrogio, [*Optimal Transport for Applied Mathematicians*](https://doi.org/10.1007/978-3-319-20828-2), Birkhäuser, 2015: Section 1.6.2.
