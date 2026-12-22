# Aumann's equilibrium existence theorem for a continuum of traders

Let $\mathcal{E}$ be an [atomless continuum exchange economy](atomless-continuum-exchange-economy.md) with $\ell$ commodities whose space of traders is $T = [0, 1]$ with Lebesgue measure, and suppose that:

- *ordering*: for every $t \in T$ there is a complete, reflexive and transitive relation $\succsim_t$ on $\Omega$ such that $w \succ_t z$ holds exactly when $w \succsim_t z$ and not $z \succsim_t w$;
- *aggregate positivity*: $\int_T e \, d\mu \gg 0$;
- *desirability*: for every $t \in T$ and all $w, z \in \Omega$ with $w \ge z$ and $w \ne z$, $w \succ_t z$;
- *continuity*: for every $t \in T$ and $z \in \Omega$ the sets $\{w \in \Omega : w \succ_t z\}$ and $\{w \in \Omega : z \succ_t w\}$ are open in $\Omega$.

Then $\mathcal{E}$ has a competitive equilibrium $(p, x)$.

## Remarks

No convexity of individual preferences is assumed, so individual demand sets may fail to be convex; integration over an atomless space of traders convexifies the aggregate preferred sets.

## Expansion

1. *Auxiliary markets.* First prove existence for auxiliary markets in which every trader holds a positive amount of every commodity and each trader's desire for each commodity is saturated beyond a fixed integrable assignment, with desirability weakened accordingly (Aumann's Auxiliary Theorem, Section 3).
2. *Convex aggregate preferred sets.* For a price vector, the individual preferred sets need not be convex, but their integral over the atomless space of traders is convex, by Lyapunov's convexity theorem.
3. *Fixed point.* From the aggregate preferred sets build a continuous map of the price simplex to itself of the form $f(p) = \bigl(p + h(p)\bigr) / \bigl(1 + \sum_i h^i(p)\bigr)$ with $h \ge 0$. Brouwer's fixed-point theorem gives a fixed point, which is an equilibrium price of the auxiliary market (Sections 4 and 5).
4. *Approximation.* Approximate the given market by a sequence of auxiliary markets with equilibria $(q^k, y^k)$ (Section 6). Pass to the limit along a subsequence of prices: Fatou's lemma in several dimensions produces an integrable limit allocation, a separate lemma shows that the limit price is a price vector, and continuity shows that the limit allocation is preference-maximal on almost every budget set.

## Depends on

- [Atomless continuum exchange economy](atomless-continuum-exchange-economy.md)

## Proof depends on

- [Lyapunov convexity theorem](../../../../MeasureTheory/measures/lyapunov-convexity-theorem/lyapunov-convexity.md)
- [Brouwer's fixed-point theorem for the standard simplex](../../../../Topology/algebraic-topology/fixed-points-antipodal-maps/brouwer-fixed-point-theorem/exists-fixed-point.md)

## Sources

- Robert J. Aumann, "Existence of Competitive Equilibria in Markets with a Continuum of Traders", *Econometrica* 34(1):1–17, 1966, [doi:10.2307/1909854](https://doi.org/10.2307/1909854): the Main Theorem of Section 2, under assumptions (2.1) (aggregate positivity), (2.2) (desirability), (2.3) (continuity) and (2.4) (measurability, part of the linked definition), with each preference derived from a complete, reflexive and transitive relation. The Auxiliary Theorem is stated in Section 3 and proved in Sections 4 and 5; the Main Theorem is deduced in Section 6.
