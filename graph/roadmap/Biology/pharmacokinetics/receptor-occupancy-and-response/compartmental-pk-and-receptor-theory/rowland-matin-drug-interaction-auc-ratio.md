# Rowland-Matin theorem for metabolic drug-drug interactions

If a fraction $f_m$ of a drug's clearance goes through an enzyme competitively inhibited at constant unbound inhibitor concentration $[I]$, the victim's AUC rises by $1/(f_m/(1+[I]/K_i)+1-f_m)$; for $f_m<1$ the rise never exceeds $1/(1-f_m)$.

Let a victim drug have linear kinetics, starting drug-free, with total clearance $\mathrm{CL}>0$ from the sampled compartment split into parallel pathways so that a fraction $f_m\in[0,1]$ passes through an enzyme competitively inhibited by a perpetrator with inhibition constant $K_i>0$. With the perpetrator at constant unbound concentration $[I]\ge0$, let that pathway's clearance be divided by $1+[I]/K_i$, all other pathways unchanged, and let the absorbed amount $FD>0$ be the same with and without the perpetrator, with areas $\mathrm{AUC}_i$ and $\mathrm{AUC}$.

**Theorem (Rowland and Matin, 1973).** Under the hypotheses above

$$
\frac{\mathrm{AUC}_i}{\mathrm{AUC}}=\frac{1}{\dfrac{f_m}{1+[I]/K_i}+1-f_m},
$$

which is nondecreasing in $[I]$. If $f_m<1$ it is bounded by $1/(1-f_m)$, its limit as $[I]/K_i\to\infty$; if $f_m=1$ it equals $1+[I]/K_i$.

## Depends on

- [Absorption AUC, distinct rates](../../first-order-oral-absorption/auc-distinct-amount.md)

## Proof depends on

- [Dost's law of corresponding areas](dost-law-of-corresponding-areas.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Law of corresponding areas for a drug-free start with linear clearance from the sampled compartment
2. Competitive inhibition at constant unbound inhibitor concentration scaling the inhibited pathway's clearance
3. Ratio of areas at equal positive absorbed doses and its bound for f_m < 1

## Sources

- [M. Rowland and S. B. Matin, *Kinetics of drug-drug interactions*, J. Pharmacokinet. Biopharm. 1 (1973), 553-567](https://doi.org/10.1007/BF01059791)
