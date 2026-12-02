# Proportional response dynamics and Shmyrev's objective

Let a [linear Fisher market](../../fisher-markets/linear-fisher-markets.md) have buyers $i = 1, \dots, n$ with budgets $B_i > 0$ normalized so that $\sum_i B_i = 1$, goods $j = 1, \dots, m$ in unit supply, and utility rates $u_{ij} > 0$ for all $i, j$. The source writes $\log u_{ij}$ in its objective and so takes every utility rate to be positive without saying so; this page assumes it explicitly, which narrows the linear Fisher market, where $u_{ij} = 0$ is allowed. A *bid matrix* is $b = (b_{ij}) \in \mathbb{R}^{n \times m}$; let

$$S = \Bigl\{ b \in \mathbb{R}^{n\times m} : b_{ij} \ge 0 \text{ for all } i,j,\ \sum_{j} b_{ij} = B_i \text{ for all } i \Bigr\},$$

and for $b \in S$ let $p_j(b) = \sum_i b_{ij}$ be the price of good $j$, the money bid on it.

- The *proportional response dynamics* start from a bid matrix $b(0) \in S$ with all entries positive. At round $t$ the prices are $p_j(t) = p_j(b(t))$, buyer $i$ receives $x_{ij}(t) = b_{ij}(t)/p_j(t)$ of good $j$, and the next bids split each budget in proportion to the utility just received:

$$b_{ij}(t+1) = B_i\, \frac{u_{ij}\, x_{ij}(t)}{\sum_{j'} u_{ij'}\, x_{ij'}(t)}.$$

All bids stay positive, so every $b(t)$ lies in $S$ and the prices stay positive (fact 1 below).
- *Shmyrev's objective* is the function $\varphi(b) = -\sum_{i,j} b_{ij} \log u_{ij} + \sum_j g(p_j(b))$ on $\mathbb{R}^{n \times m}$, where $p_j(b) = \sum_i b_{ij}$ for every $b$, $g(t) = t \log t$ for $t > 0$ and $g(t) = 0$ for $t \le 0$. On $S$ it is $-\sum_{i,j} b_{ij} \log u_{ij} + \sum_j p_j(b) \log p_j(b)$ with $0 \log 0 = 0$, the negative of the objective of Shmyrev's convex program, maximized over $S$. Only its values on $S$ are used; the extension off $S$ only makes $\varphi$ a function on the whole space.
- For $a, b \in S$ with $b$ positive, $D(a \,\|\, b) = \sum_{i,j} a_{ij} \log (a_{ij}/b_{ij})$, with $0 \log 0 = 0$, is the Kullback–Leibler divergence, and $\ell_\varphi(a; b) = \varphi(b) + \langle \nabla \varphi(b), a - b \rangle$ is the linearization of $\varphi$ at $b$.

The pages that state results about these objects use the following facts, each proved here.

1. *Positivity of the dynamics.* If $b(t) \in S$ has all entries positive, then $p_j(t) > 0$ and $x_{ij}(t) > 0$ for all $i, j$, so, since every $u_{ij} > 0$, each $b_{ij}(t+1)$ is positive, and $\sum_j b_{ij}(t+1) = B_i$ by the form of the update. By induction from $b(0)$, every $b(t)$ is a positive matrix in $S$, and every price $p_j(t)$ is positive.
2. *Convexity.* On $S$, the term $-\sum_{i,j} b_{ij} \log u_{ij}$ is linear, and each $p_j(b) = \sum_i b_{ij}$ is linear with $p_j(b) \ge 0$. The function $t \mapsto t \log t$ with $0 \log 0 = 0$ is continuous on $[0, \infty)$ and convex there: its second derivative $1/t$ is positive on $(0, \infty)$, so it is convex on $(0, \infty)$, and convexity extends to $[0, \infty)$ by continuity at $0$. A convex function of a linear map is convex, and a sum of convex functions is convex, so $\varphi$ is convex on $S$, boundary included.
3. *Differentiability and gradient.* If $p_j(b) > 0$ for every $j$, which holds at every positive $b \in S$, then the same holds on a neighborhood of $b$ in $\mathbb{R}^{n \times m}$, because each $p_j$ is continuous; there $\varphi(b) = -\sum_{i,j} b_{ij} \log u_{ij} + \sum_j p_j(b) \log p_j(b)$ is differentiable, with $\partial \varphi / \partial b_{ij} = -\log u_{ij} + \log p_j(b) + 1$, that is, $(\nabla\varphi(b))_{ij} = 1 - \log(u_{ij}/p_j(b))$.
4. *Divergence.* Let $\omega(b) = \sum_{i,j} (b_{ij} \log b_{ij} - b_{ij})$, the unnormalized negative entropy, with $0 \log 0 = 0$. At a positive $b$ its gradient is $(\log b_{ij})_{i,j}$, so for $a \in S$ its Bregman divergence $\omega(a) - \omega(b) - \sum_{i,j} \log b_{ij}\, (a_{ij} - b_{ij})$ equals $\sum_{i,j} a_{ij} \log (a_{ij}/b_{ij}) - \sum_{i,j} a_{ij} + \sum_{i,j} b_{ij}$, which is $D(a \,\|\, b)$ because $\sum_{i,j} a_{ij} = \sum_{i,j} b_{ij} = \sum_i B_i = 1$ on $S$. The same holds for the entropy $\sum_{i,j} b_{ij} \log b_{ij}$, which differs from $\omega$ by the constant $-1$ on $S$.

## Depends on

- [Linear Fisher markets](../../fisher-markets/linear-fisher-markets.md)

## Proof depends on

None. Facts 1–4 are proved inline from the definitions; they use only the derivatives of $t \log t$ and the constraint $\sum_{i,j} b_{ij} = 1$ on $S$.

## Sources

- B. Birnbaum, N. R. Devanur and L. Xiao, "Distributed algorithms via gradient descent for Fisher markets", in *Proceedings of the 12th ACM Conference on Electronic Commerce (EC '11)* (San Jose, June 5–9, 2011), <https://doi.org/10.1145/1993574.1993594>: Sections 1.1–1.2 (linear Fisher market and the dynamics (1)), Section 2 (program (2), the generalized gradient method (7), condition (8), Theorems 3 and 6, Lemma 7), Sections 3–4 (proofs, Lemma 11) and Lemma 13 with the bounds (13)–(15).
