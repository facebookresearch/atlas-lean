# Existence of the radius of convergence

Let $\sum_{k \ge 0} c_k (z - z_0)^k$ be a complex power series centred at $z_0 \in \mathbb{C}$. Then there is an $R$ that is either a real number with $R \ge 0$ or $R = \infty$, such that:

1. the series converges absolutely at every $z$ with $|z - z_0| < R$;
2. for every real $r$ with $r < R$, the series converges absolutely and uniformly on the closed disc $\{z \in \mathbb{C} : |z - z_0| \le r\}$, that is, $\sum_{k \ge 0} |c_k (z - z_0)^k|$ and $\sum_{k \ge 0} c_k (z - z_0)^k$ both converge uniformly there (their partial sums converge uniformly on that disc);
3. the series diverges at every $z$ with $|z - z_0| > R$.

When $R = \infty$, the conditions $|z - z_0| < R$ and $r < R$ hold for every $z$ and every real $r$, and condition 3 is empty. When $R = 0$, conditions 1 and 2 concern no point at all. Nothing is asserted about the points with $|z - z_0| = R$.

## Depends on

- [Complex power series centred at a point](power-series-centred-at-a-point.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the open disc for a finite radius.
- [Closed Disc](../../../not-yet-classified/amr22-problem7040/closed-disc.md)

## Proof depends on

- [Convergence at one point gives absolute convergence on the smaller disc](absolute-convergence-inside-a-point-of-convergence.md)
- [Weierstrass M-test: normal convergence implies uniform convergence](../../convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md)

## Expansion

Attach the least-upper-bound property of $\mathbb{R}$ and absolute convergence implying convergence.

## Sources

- Jiří Lebl, *Guide to Cultivating Complex Analysis*, v1.10, §2.3.2, (2.4) and Proposition 2.3.2 (p. 42), for the radius, absolute convergence inside, and divergence outside, including the zero and infinite radii. Proposition 2.3.4 and the preceding tail estimate (p. 44) give uniform convergence of both series on smaller closed discs. The partial-sum estimate on p. 42 gives convergence from absolute convergence.
- David R. Wilkins, *Course 214*, second semester 2008, §1.3 (pp. 5–6) for the least-upper-bound principle; Proposition 2.8 and §2.5, definition and proof of Theorem 2.9 (pp. 30–32), for the supremum of convergence distances and comparison from a convergent point by the M-test.
- M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), Theorem 7.4.3 (§7.4, pp. 111–112); Theorem 7.2.16.
