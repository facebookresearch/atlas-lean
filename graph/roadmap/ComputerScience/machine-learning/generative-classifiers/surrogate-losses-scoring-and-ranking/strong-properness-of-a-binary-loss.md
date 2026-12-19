# Strong properness of a binary loss

Let $c:\{-1,1\}\times[0,1]\to[0,\infty]$ be a binary loss, with $c(y,q)$ the
penalty for reporting probability $q$ for label $1$ when the outcome is $y$.
When the true probability of label $1$ is $u$, write

$$
L_c(u,q)=u\,c(1,q)+(1-u)c(-1,q),\qquad
H_c(u)=\inf_{r\in[0,1]} L_c(u,r)
$$

for the conditional risk and conditional Bayes risk. A label of probability zero
contributes zero to the expectation, even if its loss is infinite.

Restrict to proper losses: $H_c(u)=L_c(u,u)$ for every $u\in[0,1]$.
For $\lambda>0$, such a loss is **$\lambda$-strongly proper** if for all
$u,q\in[0,1]$, including the endpoints, its conditional regret satisfies

$$
L_c(u,q)-H_c(u)\ \ge\ \frac{\lambda}{2}(u-q)^2.
$$

The difference must be defined: $H_c(u)$ must be finite, while $L_c(u,q)$ may be infinite.

## Depends on

- [EReal Scoring Rule](../../../../GameTheory/mechanism-design/proper-scoring-rules/ereal-scoring-rule.md), using $-c(y,q)$ as the score for outcome $y$ and report $q$.
- [Expected Score](../../../../GameTheory/mechanism-design/proper-scoring-rules/expected-score.md)
- [Is Proper](../../../../GameTheory/mechanism-design/proper-scoring-rules/is-proper.md), for the same score.

## Proof depends on

None.

## Sources

- S. Agarwal, [*Surrogate Regret Bounds for Bipartite Ranking via Strongly Proper Losses*](https://jmlr.org/papers/volume15/agarwal14b/agarwal14b.pdf), Journal of Machine Learning Research 15 (2014), §2.2, p. 1656, (8)–(10) for the conditional quantities, §2.3.1, p. 1657, (13) for the properness assumption, and §4, Definition 7, p. 1661 for the quadratic bound.
