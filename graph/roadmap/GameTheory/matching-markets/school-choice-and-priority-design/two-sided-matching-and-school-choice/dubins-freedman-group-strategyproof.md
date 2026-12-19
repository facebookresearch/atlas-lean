# Dubins-Freedman Machiavelli theorem

Under men-proposing deferred acceptance, no coalition of men can jointly misreport their preferences so that every member of the coalition ends up with a strictly preferred partner.

**Setting.** A marriage market consists of finite disjoint sets $M$ of men and $W$ of women. Each man has a strict preference $P_m$ over $W\cup\{m\}$ and each woman a strict preference $P_w$ over $M\cup\{w\}$, where being matched to oneself means remaining single. For a profile $P$, let $\mathrm{DA}^M(P)$ be the matching produced by the men-proposing deferred acceptance algorithm, which is the men-optimal stable matching for $P$.

**Theorem (Dubins and Freedman 1981).** Let $P$ be the true profile, let $C\subseteq M$ be nonempty, and let $P'_C=(P'_m)_{m\in C}$ be any preferences for the men in $C$. Put $\mu=\mathrm{DA}^M(P)$ and $\mu'=\mathrm{DA}^M(P'_C,P_{-C})$. Then it is not the case that

$$ \mu'(m)\,P_m\,\mu(m)\quad\text{for every }m\in C. $$

**Remarks.**

- Taking $C=\{m\}$ shows that truthful reporting is a dominant strategy for every man under men-proposing deferred acceptance.
- The conclusion is sharp: a coalition may be able to make some members strictly better off while others are indifferent.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. E. Dubins and D. A. Freedman, Machiavelli and the Gale-Shapley Algorithm, American Mathematical Monthly 88(7) (1981) 485-494: [doi:10.1080/00029890.1981.11995301](https://doi.org/10.1080/00029890.1981.11995301).
