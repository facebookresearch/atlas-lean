# Boyd–Ghosh–Prabhakar–Shah randomized gossip averaging

In randomized pairwise gossip, a ticking node averages with a random neighbour. With λ₂ the second largest eigenvalue of the expected averaging matrix, assuming λ₂ < 1, the ε-averaging time is 1 tick if λ₂ = 0, and for 0 < λ₂ < 1 at most ⌈3 log(1/ε)/log(1/λ₂)⌉ and, for ε < 1/2, at least log(1/(2ε))/log(1/λ₂); λ₂ is convex in the selection probabilities.

**Theorem (Boyd, Ghosh, Prabhakar and Shah, 2006).** Let $G = (V, E)$ be a connected graph on $V = \{1, \dots, n\}$, $n \ge 2$, and let $P = (P_{ij})$ be a stochastic matrix with $P_{ij} > 0$ only if $i = j$ or $\{i, j\} \in E$. Each node $i$ holds a real value $x_i(0)$, and the time is counted in global clock ticks: at tick $k = 0, 1, 2, \dots$ a node $i$ is chosen uniformly at random, it chooses a node $j$ with probability $P_{ij}$, independently of the past, and both set their values to the average $(x_i(k) + x_j(k))/2$. Thus $x(k+1) = W(k)\, x(k)$, where $W(k) = I - \tfrac12 (e_i - e_j)(e_i - e_j)^{\mathsf T}$ with probability $P_{ij}/n$, the matrices $W(k)$ being independent and identically distributed. Let $\overline W = \mathbb E[W(k)] = I - \tfrac{1}{2n}D + \tfrac{1}{2n}(P + P^{\mathsf T})$ with $D = \mathrm{diag}\bigl((P + P^{\mathsf T})\mathbf 1\bigr)$, a symmetric doubly stochastic positive semidefinite matrix, and let $\lambda_2 = \lambda_2(\overline W) \in [0, 1]$ be its second largest eigenvalue; assume $\lambda_2 < 1$. Let $\bar x = \tfrac1n \sum_i x_i(0)$, let $\lVert\cdot\rVert$ be the Euclidean norm, and for $\varepsilon \in (0, 1)$ define the *$\varepsilon$-averaging time* (a nonnegative integer)

$$
T_{\mathrm{ave}}(\varepsilon, P) = \sup_{x(0) \ne 0} \inf\Bigl\{ k : \Pr\Bigl[ \frac{\lVert x(k) - \bar x \mathbf 1 \rVert}{\lVert x(0) \rVert} \ge \varepsilon \Bigr] \le \varepsilon \Bigr\}.
$$

Then the sum of the values is preserved and $x(k) \to \bar x \mathbf 1$ in mean square. If $\lambda_2 = 0$, then $x(1) = \bar x\mathbf 1$ almost surely and $T_{\mathrm{ave}}(\varepsilon, P) = 1$ for every $\varepsilon \in (0, 1)$ (exact consensus after one tick, as for two nodes that always call each other). If $0 < \lambda_2 < 1$, then for every $\varepsilon \in (0, 1)$

$$
T_{\mathrm{ave}}(\varepsilon, P) \le \left\lceil \frac{3 \log(1/\varepsilon)}{\log(1/\lambda_2)} \right\rceil,
$$

and for every $\varepsilon \in (0, 1/2)$

$$
T_{\mathrm{ave}}(\varepsilon, P) \ge \frac{\log(1/(2\varepsilon))}{\log(1/\lambda_2)},
$$

so the averaging time is governed by $\lambda_2$ (the source states its lower bound, Theorem 3, as $0.5\log(1/\varepsilon)/\log(1/\lambda_2)$, which the displayed bound implies for $\varepsilon \le 1/4$). Finally, $\lambda_2(\overline W)$ is a convex function of $P$, and minimizing it over the stochastic matrices supported on $G$ is a semidefinite program.

## Expansion

Each $W(k)$ is a symmetric projection, $W(k)^{\mathsf T} W(k) = W(k)$, and fixes $\mathbf 1$, so the deviation $y(k) = x(k) - \bar x \mathbf 1$ satisfies $y(k+1) = W(k)\, y(k)$, stays orthogonal to $\mathbf 1$, and

$$
\mathbb E\bigl[\lVert y(k+1) \rVert^2 \mid y(k)\bigr] = y(k)^{\mathsf T}\, \overline W\, y(k) \le \lambda_2(\overline W)\, \lVert y(k) \rVert^2,
$$

because $\overline W$ is symmetric with largest eigenvalue $1$ on the eigenvector $\mathbf 1$. Iterating, $\mathbb E \lVert y(k) \rVert^2 \le \lambda_2(\overline W)^k \lVert y(0) \rVert^2 \le \lambda_2(\overline W)^k \lVert x(0) \rVert^2$, and Markov's inequality gives $\Pr[\lVert y(k) \rVert \ge \varepsilon \lVert x(0) \rVert] \le \varepsilon^{-2} \lambda_2(\overline W)^k$, which is at most $\varepsilon$ once the integer $k$ satisfies $k \ge 3 \log(1/\varepsilon) / \log(1/\lambda_2)$; if $\lambda_2 = 0$ the same identity gives $y(1) = 0$ almost surely, while $k = 0$ fails for $x(0) \perp \mathbf 1$. For the lower bound, take $x(0) = u$, a unit eigenvector of $\lambda_2$ orthogonal to $\mathbf 1$, so $\bar x = 0$ and $y(k) = x(k)$. By independence $\mathbb E[u^{\mathsf T} y(k)] = u^{\mathsf T}\overline W^k u = \lambda_2^k$, and since each $W(k)$ is a projection, $|u^{\mathsf T} y(k)| \le \lVert y(k) \rVert \le 1$. If the event $\lVert y(k) \rVert \ge \varepsilon$ has probability at most $\varepsilon$, then $\lambda_2^k \le \Pr[\lVert y(k)\rVert \ge \varepsilon] + \varepsilon \le 2\varepsilon$, so $k \ge \log(1/(2\varepsilon))/\log(1/\lambda_2)$. The formula for $\overline W$ follows from $\sum_{i,j}P_{ij}(e_i - e_j)(e_i - e_j)^{\mathsf T} = D - P - P^{\mathsf T}$. Convexity holds because $\overline W$ depends affinely on $P$ (with $D$ diagonal and linear in $P$), and $\lambda_2$ of a symmetric matrix with known top eigenvector $\mathbf 1$ is the maximum of $v^{\mathsf T} \overline W v$ over unit vectors $v \perp \mathbf 1$, a convex function of the matrix. Unlike maximum propagation, in which nodes forward the largest value seen, averaging contracts the deviation only geometrically, at the rate $\lambda_2(\overline W)$ per tick.

Key unstated prerequisites needed before this node is ready for formalization:

- Independent random symmetric projection matrices and the expected averaging matrix $\overline W$.
- Spectral properties of symmetric doubly stochastic matrices and the second largest eigenvalue.
- Mean-square contraction and Markov's inequality for the $\varepsilon$-averaging time.
- Convexity of $\lambda_2$ over a linear family of symmetric matrices and the semidefinite programming formulation.

## Depends on

None.

## Proof depends on

None.

## Sources

- Stephen Boyd, Arpita Ghosh, Balaji Prabhakar and Devavrat Shah, "Randomized gossip algorithms", *IEEE Transactions on Information Theory* 52(6), 2006, 2508–2530, [https://doi.org/10.1109/tit.2006.874516](https://doi.org/10.1109/tit.2006.874516) (the averaging model, the definition of the $\varepsilon$-averaging time, Theorem 3 with the upper and lower bounds in terms of $\lambda_2$, and the semidefinite programming formulation; author copy at [stanford.edu](https://stanford.edu/~boyd/papers/pdf/gossip.pdf)).
