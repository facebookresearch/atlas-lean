# Ownership and monitoring after hiring a professional manager

In the [founder succession model](founder-succession-model.md), suppose that the revenues under a professional manager are $v_M > 0$, that the manager's net outside utility is $c \ge 0$ and that the founder hires a professional manager, choosing a retained stake $\alpha \in [0, 1]$ and a wage rate $w \ge 0$, the monitoring $m \in [0, 1]$ then being his date-$2$ choice. His smallest optimal retained stake $\alpha^*$, and his optimal wage rate $w^*$ and monitoring $m^*$, depend on legal protection $\bar\phi$ as follows (when $c = 0$ in case 2, every $\alpha \in [\alpha^*, 1]$ is optimal, and when $\bar\phi = 0$ every $\alpha$ is).

1. If $\bar\phi \le c/v_M$: $\alpha^* = 0$, $w^* = c/v_M - \bar\phi$, $m^* = 0$, and $V^S = v_M - c$.
2. If $c/v_M < \bar\phi \le c/v_M + v_M/k$: $\alpha^* = \dfrac{k}{v_M}\Bigl(\bar\phi - \dfrac{c}{v_M}\Bigr)$, $w^* = 0$, $m^* = \bar\phi - c/v_M$, and $V^S = v_M - c - \dfrac{k}{2}\Bigl(\bar\phi - \dfrac{c}{v_M}\Bigr)^2$.
3. If $\bar\phi > c/v_M + v_M/k$: $\alpha^* = 1$, $w^* = 0$, $m^* = v_M/k$, and $V^S = v_M(1 - \bar\phi) + v_M^2/(2k)$; the manager keeps a rent $(\bar\phi - v_M/k)v_M - c$.

## Expansion

Statement prerequisites:

- [Founder's choice between family and professional management](founder-succession-model.md)

Proof prerequisites:

No page of this wiki. The source proof (its appendix, Lemma 2): when the participation constraint is slack, welfare increases in the retained stake and decreases in the wage, giving case 3; otherwise substituting the binding constraint makes welfare decrease in the wage, so the founder sets the lowest wage compatible with a nonnegative stake, giving cases 1 and 2.

## Sources

- M. Burkart, F. Panunzi and A. Shleifer, "Family Firms", *Journal of Finance* 58(5):2167–2201, 2003, [doi:10.1111/1540-6261.00601](https://doi.org/10.1111/1540-6261.00601), locators refer to the authors' accepted manuscript at LSE Research Online, eprint 69549, <http://eprints.lse.ac.uk/69549/>: Lemma 2 and the analysis before it in Section II.B, pp. 13–17, and the proofs of Lemmas 2 and 3 in the appendix, pp. 49 and 51. Lemma 2 gives an optimal stake in each regime. It does not prove the two boundary descriptions of all optimal stakes. Footnote 6 assumes that the legal diversion cap plus the wage rate is less than one; the comparison here imposes no such upper bound.
