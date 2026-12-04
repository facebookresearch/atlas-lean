# No one-sided dominant-strategy mechanism beats e/(e − 1)

In [bilateral trade with joint values](bilateral-trade-with-jointly-distributed-values.md), for $k \ge 2$ and $\varepsilon > 0$ let $\mathcal F^{k,\varepsilon}$ have buyer values in $[1, k] \cup \{k + 1\}$ with density $1/(b + \varepsilon)^2$ on $[1, k]$ and an atom $\frac{1}{k + \varepsilon} + \frac{\varepsilon}{1 + \varepsilon}$ at $k + 1$, and, given $b$, seller values with distribution

$$
\mathcal F^{k,\varepsilon}_{s \mid b}(s) = \frac{b \varepsilon / e}{b - s + \varepsilon} \ \text{ for } 0 \le s \le b \cdot \tfrac{e - 1}{e} + \varepsilon, \qquad 1 \ \text{ above}.
$$

Then the approximation ratio of every one-sided dominant-strategy mechanism for $\mathcal F^{k,\varepsilon}$ tends to at least $\frac{e}{e - 1}$ as $\varepsilon \to 0$ and $k \to \infty$. Hence the buyer-offering mechanism is optimal among one-sided dominant-strategy mechanisms.

## Proof sketch

Under $\mathcal F^{k,\varepsilon}$ a zero-value seller faces an almost equal-revenue buyer and every buyer faces an almost equal-profit seller. If the mechanism is dominant strategy for the buyer, the seller's report fixes the offer, and a Bayesian incentive compatible seller makes the highest offer at $s = 0$; if it is dominant strategy for the seller, a Bayesian incentive compatible buyer makes the same offer at every value, so it is a fixed price. Either way the welfare is at most that of an allocation rule $x_p$ for some $p$, whose limit welfare is computed explicitly.

## Depends on

- [Bilateral trade with jointly distributed values](bilateral-trade-with-jointly-distributed-values.md)

## Proof depends on

- [The buyer-offering mechanism earns a 1 − 1/e fraction of welfare](the-buyer-offering-mechanism-earns-a-1-1-over-e-fraction-of-welfare.md)

## Sources

- Shahar Dobzinski and Ariel Shaulker, "Bilateral Trade with Correlated Values", Proceedings of the 56th Annual ACM Symposium on Theory of Computing (STOC 2024), 237–246, doi:10.1145/3618260.3649659, Section 4, Theorem 4.1, Definition 4.2, Claims 4.3–4.5 and Lemmas 4.6–4.7 (pp. 242–245).
