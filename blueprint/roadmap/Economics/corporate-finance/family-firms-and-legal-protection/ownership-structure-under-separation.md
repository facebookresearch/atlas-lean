# Ownership and monitoring after hiring a professional manager

In the [founder succession model](founder-succession-model.md), suppose that the revenues under a professional manager are $v_M > 0$, that the manager's net outside utility is $c \ge 0$ and that the founder hires a professional manager, choosing a retained stake $\alpha \in [0, 1]$ and a wage rate $w \ge 0$, the monitoring $m \in [0, 1]$ then being his date-$2$ choice. His smallest optimal retained stake $\alpha^*$, and his optimal wage rate $w^*$ and monitoring $m^*$, depend on legal protection $\bar\phi$ as follows (when $c = 0$ in case 2, every $\alpha \in [\alpha^*, 1]$ is optimal, and when $\bar\phi = 0$ every $\alpha$ is).

1. If $\bar\phi \le c/v_M$: $\alpha^* = 0$, $w^* = c/v_M - \bar\phi$, $m^* = 0$, and $V^S = v_M - c$.
2. If $c/v_M < \bar\phi \le c/v_M + v_M/k$: $\alpha^* = \dfrac{k}{v_M}\Bigl(\bar\phi - \dfrac{c}{v_M}\Bigr)$, $w^* = 0$, $m^* = \bar\phi - c/v_M$, and $V^S = v_M - c - \dfrac{k}{2}\Bigl(\bar\phi - \dfrac{c}{v_M}\Bigr)^2$.
3. If $\bar\phi > c/v_M + v_M/k$: $\alpha^* = 1$, $w^* = 0$, $m^* = v_M/k$, and $V^S = v_M(1 - \bar\phi) + v_M^2/(2k)$; the manager keeps a rent $(\bar\phi - v_M/k)v_M - c$.

## Remarks

Burkart, Panunzi and Shleifer restrict the wage to $w \ge 0$ in their appendix, in the proof of Lemma 2 (p. 49), where the founder sets $w$ at the lowest value compatible with $w \ge 0$ and $\alpha \ge 0$, and in the proof of Lemma 3, the case with collusion (p. 51), where he chooses the lowest monitoring compatible with $m \ge 0$ and $w \ge 0$; their discussion of Lemma 2 takes the restriction for granted (p. 17). The model itself, in which the founder pays the manager a wage $w v_M$ (p. 14), states no sign for the wage. Without that restriction cases 2 and 3 fail: with $v_F = 6$, $v_M = 10$, $c = 1$, $k = 40$ and $\bar\phi = 1/5$, which satisfy the model's assumptions and fall in case 2, the case gives $V^S = 44/5$, while $\alpha = m = 0$ and $w = -1/10$ meet the manager's participation constraint $(w + \bar\phi - m)v_M \ge c$ with equality and give $V^S = (1 - w - \bar\phi + m)v_M = 9$.

The source leaves $v_M > 0$ and $c \ge 0$ implicit in the thresholds $c/v_M$ and $c/v_M + v_M/k$ of its Lemma 2 (pp. 16–17). For $c < 0$ the participation constraint never binds when $m \le \bar\phi$, the monitoring $m^*$ of cases 2 and 3 can exceed $\bar\phi$, and the stated welfare is not attained. With $v_F = 6$, $v_M = 10$, $c = -1$, $k = 40$ and $\bar\phi = 1/5$, which satisfy the model's assumptions and fall in case 3, the case gives $m^* = 1/4 > \bar\phi$ and $V^S = 37/4$, while the founder's date-$2$ monitoring is $\min\{\bar\phi, \alpha v_M/k\} \le 1/5$ and his best welfare, at $w = 0$ and $m = 1/5$, is $46/5$. The case of a nonnegative wage and that of a nonnegative outside utility are independent: the first counterexample has $c = 1 \ge 0$, the second $w^* = 0$.

The two counterexamples are derived here, not stated in the source.

## Depends on

- [Founder's choice between family and professional management](founder-succession-model.md)

## Proof depends on

No page of this wiki. The source proof (its appendix, Lemma 2): when the participation constraint is slack, welfare increases in the retained stake and decreases in the wage, giving case 3; otherwise substituting the binding constraint makes welfare decrease in the wage, so the founder sets the lowest wage compatible with a nonnegative stake, giving cases 1 and 2.

## Sources

- M. Burkart, F. Panunzi and A. Shleifer, "Family Firms", *Journal of Finance* 58(5):2167–2201, 2003, [doi:10.1111/1540-6261.00601](https://doi.org/10.1111/1540-6261.00601), locators refer to the authors' accepted manuscript at LSE Research Online, eprint 69549, <http://eprints.lse.ac.uk/69549/>: Lemma 2 and the analysis before it in Section II.B, pp. 13–17, and the proofs of Lemmas 2 and 3 in the appendix, pp. 49 and 51.
