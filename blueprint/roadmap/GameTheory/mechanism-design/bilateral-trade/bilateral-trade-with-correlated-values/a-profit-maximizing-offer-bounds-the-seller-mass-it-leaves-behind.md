# A profit-maximizing offer bounds the seller mass it leaves behind

In [bilateral trade with joint values](bilateral-trade-with-jointly-distributed-values.md), fix the buyer's value $b$, write $\mathcal F$ for $\mathcal F_{s \mid b}$ and let $p$ be the buyer's profit-maximizing offer, with $q_1 = \mathcal F(p)$ and $q_2 = \mathcal F(b)$. Then

$$
\mathbb E_{s \sim \mathcal F}[s \mid p < s \le b] \cdot (q_2 - q_1) \ge q_1 \cdot (b - p) \cdot \ln \frac{q_1}{q_2} + b \cdot (q_2 - q_1).
$$

## Proof sketch

Since $p$ maximizes profit, $\mathcal F(p') \le u / (b - p')$ for every $p' < b$, where $u = q_1 (b - p)$. Integrate $\mathbb E[s\, \mathbb 1_{p < s \le b}]$ by parts and bound $\mathcal F$ by this envelope below $b - u/q_2$ and by $q_2$ above it; the integral of the envelope gives the logarithm.

## Depends on

- [Bilateral trade with jointly distributed values](bilateral-trade-with-jointly-distributed-values.md)

## Proof depends on

None.

## Sources

- Shahar Dobzinski and Ariel Shaulker, "Bilateral Trade with Correlated Values", Proceedings of the 56th Annual ACM Symposium on Theory of Computing (STOC 2024), 237–246, doi:10.1145/3618260.3649659, Section 3.1, Lemma 3.2 and its proof (pp. 240–241).
