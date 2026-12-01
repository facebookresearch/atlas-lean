# Proportional response dynamics and Shmyrev's objective

Let a [linear Fisher market](../../fisher-markets/linear-fisher-markets.md) have buyers $i = 1, \dots, n$ with budgets $B_i > 0$ normalized so that $\sum_i B_i = 1$, goods $j = 1, \dots, m$ in unit supply, and utility rates $u_{ij} > 0$ for all $i, j$. The source writes $\log u_{ij}$ in its objective and so takes every utility rate to be positive without saying so; this page assumes it explicitly, which narrows the linear Fisher market, where $u_{ij} = 0$ is allowed. A *bid matrix* is $b = (b_{ij}) \in \mathbb{R}^{n \times m}$; let

$$S = \Bigl\{ b \in \mathbb{R}^{n\times m} : b_{ij} \ge 0 \text{ for all } i,j,\ \sum_{j} b_{ij} = B_i \text{ for all } i \Bigr\},$$

and for $b \in S$ let $p_j(b) = \sum_i b_{ij}$ be the price of good $j$, the money bid on it.

- The *proportional response dynamics* start from a bid matrix $b(0) \in S$ with all entries positive. At round $t$ the prices are $p_j(t) = p_j(b(t))$, buyer $i$ receives $x_{ij}(t) = b_{ij}(t)/p_j(t)$ of good $j$, and the next bids split each budget in proportion to the utility just received:

$$b_{ij}(t+1) = B_i\, \frac{u_{ij}\, x_{ij}(t)}{\sum_{j'} u_{ij'}\, x_{ij'}(t)}.$$

All bids stay positive, so every $b(t)$ lies in $S$ and the prices stay positive.
- *Shmyrev's objective* is the convex function $\varphi(b) = -\sum_{i,j} b_{ij} \log u_{ij} + \sum_j p_j(b) \log p_j(b)$ on $S$, with $0 \log 0 = 0$; it is the negative of the objective of Shmyrev's convex program, maximized over $S$.
- For $a, b \in S$ with $b$ positive, $D(a \,\|\, b) = \sum_{i,j} a_{ij} \log (a_{ij}/b_{ij})$ is the Kullback–Leibler divergence, which is the Bregman divergence of the unnormalized negative entropy $\sum_{i,j} (b_{ij} \log b_{ij} - b_{ij})$ on $S$; and $\ell_\varphi(a; b) = \varphi(b) + \langle \nabla \varphi(b), a - b \rangle$ is the linearization of $\varphi$ at $b$, where $(\nabla\varphi(b))_{ij} = 1 - \log(u_{ij}/p_j(b))$.

## Depends on

- [Linear Fisher markets](../../fisher-markets/linear-fisher-markets.md)

## Proof depends on

None.

## Sources

- B. Birnbaum, N. R. Devanur and L. Xiao, "Distributed algorithms via gradient descent for Fisher markets", in *Proceedings of the 12th ACM Conference on Electronic Commerce (EC '11)* (San Jose, June 5–9, 2011), <https://doi.org/10.1145/1993574.1993594>: Sections 1.1–1.2 (linear Fisher market and the dynamics (1)), Section 2 (program (2), the generalized gradient method (7), condition (8), Theorems 3 and 6, Lemma 7), Sections 3–4 (proofs, Lemma 11) and Lemma 13 with the bounds (13)–(15).
