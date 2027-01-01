# Maskin-Riley asymmetric auctions

In a two-bidder first-price auction in which one bidder's value distribution conditionally dominates the other's, the weak bidder bids at least as aggressively as the strong bidder at every common value of the active interval, so the first-price auction can misallocate and no general revenue ranking with the second-price auction holds.

**Setting.** Consider the [asymmetric first-price auction](asymmetric-first-price-auction-model.md) with two bidders, a strong bidder $s$ and a weak bidder $w$, without atoms, whose supports $[\underline v,\bar v_s]$ and $[\underline v,\bar v_w]$ share the lower endpoint $\underline v$ and satisfy $\bar v_w\leq\bar v_s$, and with reserve $\underline v\leq r<\bar v_w$, strictly below both upper endpoints. Assume $s$ is stronger than $w$ in the sense of conditional stochastic dominance: for all $x<v$ in the common support with $F_s(v)>0$ and $F_w(v)>0$,

$$ \frac{F_s(x)}{F_s(v)}\leq\frac{F_w(x)}{F_w(v)}. $$

**Theorem (Maskin and Riley 2000).** Let $(\beta_s,\beta_w)$ be an equilibrium in increasing strategies, and let $I$ be a nondegenerate interval of common values such that at every value in its interior both bidders bid at least $r$, both strategies are continuous, and the inverse bid functions satisfy the first-order conditions given below. Then for every $v$ in the interior of $I$, and at its endpoints for the continuous extensions from the interior,

$$ \beta_w(v)\geq\beta_s(v). $$

Consequently, whenever the inequality is strict on a set of values of positive probability, the first-price auction awards the object to the lower-value bidder with positive probability, whereas the second-price auction awards the object to the highest-value bidder whenever that bidder meets the reserve. A positive reserve can still prevent an unrestricted welfare-maximizing sale.

**Remark.** Maskin and Riley also exhibit classes of distribution pairs, obtained by shifting or stretching a common distribution, under which first-price revenue exceeds second-price revenue, and classes under which the ranking reverses; revenue equivalence fails under asymmetry.

## Expansion

- Write the equilibrium in terms of inverse bid functions $\phi_s,\phi_w$ on a common bid interval; bidder $i$ with value $\phi_i(b)$ bidding $b$ satisfies the first-order condition $(\phi_i(b)-b)\,f_j(\phi_j(b))\,\phi_j'(b)=F_j(\phi_j(b))$ for $j\neq i$.
- Show that for the continuous representatives on the active interval both bidders share the same lowest and highest equilibrium bids. Optimality holds for almost every value only, so a bid at a single value can be changed freely, and continuity on the set of values at which a bidder bids at least $r$ is no help when that set is a single point: for identical uniform values on $[0,1]$ and $r=2$, let both bid $0$ except at the value $1$, where $w$ bids $2$ and $s$ bids $3$.
- Use conditional stochastic dominance to rule out a crossing of $\phi_s$ below $\phi_w$, comparing the two differential equations at a putative crossing point, which yields $\phi_s(b)\geq\phi_w(b)$ for all bids $b$.
- Translate $\phi_s\geq\phi_w$ into $\beta_w(v)\geq\beta_s(v)$ in the interior of $I$.

## Depends on

- [Asymmetric first-price auction](asymmetric-first-price-auction-model.md)

## Proof depends on

- [Asymmetric first-price auction](asymmetric-first-price-auction-model.md)

## Sources

- E. Maskin and J. Riley, Asymmetric Auctions, Review of Economic Studies 67(3) (2000) 413-438: [doi:10.1111/1467-937x.00137](https://doi.org/10.1111/1467-937x.00137).
