# Rabin's calibration theorem

If an expected-utility maximizer with strictly increasing, concave utility of wealth turns down a small favorable 50-50 gamble at every wealth level, then the same person turns down 50-50 gambles with a moderate loss and very large gains.

**Setting.** Wealth is a real number $w$, and the decision maker evaluates a gamble by the expected value of a strictly increasing, concave utility of final wealth $u\colon \mathbb{R} \to \mathbb{R}$. For $\ell, g \gt 0$, the *50-50 gamble lose $\ell$, gain $g$* at wealth $w$ yields final wealth $w - \ell$ or $w + g$ with probability $1/2$ each, and it is *rejected* at $w$ if $\tfrac12 u(w - \ell) + \tfrac12 u(w + g) \lt u(w)$.

**Theorem (Rabin 2000, Appendix).** Let $0 \lt \ell \lt g \le 2\ell$, and suppose that the 50-50 gamble lose $\ell$, gain $g$ is rejected at every $w \in \mathbb{R}$. Let $k$ and $m$ be positive integers with

$$2 \sum_{i=1}^{k} \Big( \frac{g}{\ell} \Big)^{i-1} \gt \sum_{i=0}^{m+1} \Big( \frac{\ell}{g} \Big)^{i}.$$

Then the 50-50 gamble lose $2k\ell$, gain $mg$ is rejected at every $w$:

$$\tfrac12\, u(w - 2k\ell) + \tfrac12\, u(w + mg) \lt u(w) \quad \text{for every } w \in \mathbb{R}.$$

In particular, if $2 \sum_{i=1}^{k} (g/\ell)^{i-1} \ge g/(g - \ell)$, then the 50-50 gamble lose $2k\ell$, gain $G$ is rejected at every $w$ for every $G \gt 0$.

For example, with $\ell = 100$, $g = 110$ and $k = 5$ we have $2 \sum_{i=1}^{5} (1.1)^{i-1} = 12.2102 \ge 11 = g/(g - \ell)$, so rejecting lose 100, gain 110 at every wealth level forces rejecting lose 1000, gain $G$ at every wealth level for every $G \gt 0$.

## Proof sketch

Fix $w$ and write $r = u(w) - u(w - \ell) \gt 0$. Losses: concavity gives $u(w - \ell) - u(w - 2\ell) \ge r$. Suppose both $\ell$-steps of $[w - 2j\ell, w - 2(j-1)\ell]$ are at least $t$, and let $a = w - 2j\ell$. Since $\ell \lt g \le 2\ell$, concavity gives $u(a + g) - u(a + \ell) \ge (g - \ell)\,t/\ell$, so $u(a + g) - u(a) \ge (g/\ell)\,t$; rejection at $a$ gives $u(a) - u(a - \ell) \gt u(a + g) - u(a) \ge (g/\ell)\,t$, and concavity gives the same bound for $u(a - \ell) - u(a - 2\ell)$. By induction $u(w) - u(w - 2k\ell) \ge 2 r \sum_{i=1}^{k} (g/\ell)^{i-1}$. Gains: rejection at $w$ gives $u(w + g) - u(w) \lt r$; if $u(b) - u(b - g) \lt s$ with $b = w + jg$, concavity gives $u(b) - u(b - \ell) \le (\ell/g)\,s$ and rejection at $b$ gives $u(b + g) - u(b) \lt u(b) - u(b - \ell) \lt (\ell/g)\,s$. By induction $u(w + mg) - u(w) \lt r \sum_{i=0}^{m-1} (\ell/g)^{i} \le r \sum_{i=0}^{m+1} (\ell/g)^{i}$. Under the hypothesis on $k$ and $m$ the utility loss $u(w) - u(w - 2k\ell)$ exceeds the utility gain $u(w + mg) - u(w)$, which is the claim. For the last statement, $\sum_{i=0}^{m+1} (\ell/g)^{i} \lt g/(g - \ell)$ for every $m$, and every $G \gt 0$ is at most $mg$ for some $m$, so rejection follows because $u$ is increasing.

## Sources

- Matthew Rabin, *Risk Aversion and Expected-Utility Theory: A Calibration Theorem*, *Econometrica* 68(5):1281–1292, 2000, [doi:10.1111/1468-0262.00158](https://doi.org/10.1111/1468-0262.00158): Appendix, Theorem, pp. 1289–1290, part (i) (the lower bound on utility losses, under $g \le 2\ell$) with its proof, p. 1290, and the Corollary with its proof, p. 1291 (the inequality between the loss and gain bounds displayed above); Introduction, p. 1282, and Section 2 with Table I, pp. 1283–1284 (the lose 100, gain 110 example: rejection of lose 1000 with any gain).
