# The buyer-offering mechanism earns a 1 − 1/e fraction of welfare

In [bilateral trade with joint values](bilateral-trade-with-jointly-distributed-values.md):

1. for every joint distribution $\mathcal F$ for which the buyer-offering mechanism is well defined, it provides an $\frac{e}{e - 1}$-approximation to the optimal welfare;
2. for every joint distribution $\mathcal F$ and every $\varepsilon > 0$, some one-sided dominant-strategy mechanism provides an $\frac{e}{e - 1} + O(\varepsilon)$ approximation.

## Proof sketch

It suffices to fix the buyer's value $b$. With $q_1 = \mathcal F(p)$ and $q_2 = \mathcal F(b)$, the ratio is at most $b q_2 / (b q_1 + \mathbb E[s \mid p < s \le b](q_2 - q_1))$; [the profit-maximization bound](a-profit-maximizing-offer-bounds-the-seller-mass-it-leaves-behind.md) and optimizing over $q_1 / q_2$ give at most $e / (e - 1)$. When no profit-maximizing offer exists, an offer within $\varepsilon$ of the supremum profit works with an extra $O(\varepsilon)$.

## Depends on

- [Bilateral trade with jointly distributed values](bilateral-trade-with-jointly-distributed-values.md)

## Proof depends on

- [A profit-maximizing offer bounds the seller mass it leaves behind](a-profit-maximizing-offer-bounds-the-seller-mass-it-leaves-behind.md)

## Sources

- Shahar Dobzinski and Ariel Shaulker, "Bilateral Trade with Correlated Values", Proceedings of the 56th Annual ACM Symposium on Theory of Computing (STOC 2024), 237–246, doi:10.1145/3618260.3649659, Section 3, Theorem 3.1 and its proof (pp. 240–241).
