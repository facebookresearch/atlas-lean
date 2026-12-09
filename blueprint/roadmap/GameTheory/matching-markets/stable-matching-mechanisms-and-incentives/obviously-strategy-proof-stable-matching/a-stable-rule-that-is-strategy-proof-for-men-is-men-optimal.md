# A stable rule that is strategy-proof for men is men-optimal

Fix women's preference lists $\bar q$ over men in a two-sided matching market where lists may be incomplete. Let $C$ be a matching rule that, for every profile $\bar p$ of men's lists, picks a [stable matching with singles](../../rural-hospitals-theorem/is-stable-single.md). If $C$ is strategy-proof for every man, then, for every profile $\bar p$, every man weakly prefers $C(\bar p)$ to every stable matching. So $C(\bar p)$ is the men-optimal stable matching.

## Expansion

Statement prerequisites:

- [Stable matching with singles](../../rural-hospitals-theorem/is-stable-single.md)

Proof prerequisites:

- [Rural hospitals theorem, marriage case: every stable matching matches the same men](../../rural-hospitals-theorem/rural-hospitals-same-men.md)

Suppose some stable matching $\nu$ at $\bar p$ and some man $m$ have $\nu(m) \succ_m C_m(\bar p)$. Then $\nu(m)$ is a woman $w$.

- Let $p'_m$ be $p_m$ truncated after $w$, so that only the women $m$ ranks weakly above $w$ stay acceptable. Put $\bar p' = (p'_m, \bar p_{-m})$.
- $\nu$ is stable at $\bar p'$. Its partner for $m$ is still acceptable. Any woman $m$ prefers to $w$ under $p'_m$ is one he prefers under $p_m$, so no new blocking pair appears, and the other agents' lists are unchanged.
- $C(\bar p')$ is also stable at $\bar p'$. By the rural hospitals theorem, $m$ is matched in it, since he is matched in $\nu$.
- His partner is acceptable under $p'_m$, so under $p_m$ he weakly prefers it to $w$, which he strictly prefers to $C_m(\bar p)$.
- So reporting $p'_m$ is profitable for $m$, contradicting strategy-proofness.

## Sources

- Itai Ashlagi and Yannai A. Gonczarowski, "Stable matching mechanisms are not obviously strategy-proof", Journal of Economic Theory (2018), as numbered in the authors' arXiv version (v5), Section 2.3, Theorem 1 (attributed there to Gale and Sotomayor 1985 and Chen et al. 2016). <https://doi.org/10.1016/j.jet.2018.07.001>
