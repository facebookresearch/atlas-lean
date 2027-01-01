# Sarin–Wakker axiomatization of nonadditive expected utility

When a rich class of unambiguous events supports Savage-style subjective expected utility, cumulative dominance extends the evaluation to ambiguous acts as a Choquet expected utility whose capacity is additive on the unambiguous events.

**Setting.** Let $S$ be a state space with algebra $\Sigma$, and let $\mathcal{U}\subseteq\Sigma$ be a class of unambiguous events closed under complements and disjoint unions, containing $\emptyset$ and $S$. Let $X$ be an outcome set and $\mathcal{F}$ the simple acts; unambiguous acts are $\mathcal{U}$-measurable. For events $E,F$, write $E\succsim^{b}F$ if betting on $E$ is weakly preferred to betting on $F$, where a bet on an event pays the better of two fixed outcomes $x\succ y$ on the event and $y$ off it. Cumulative dominance: if $\{f\succsim x\}\succsim^{b}\{g\succsim x\}$ for every $x\in X$, then $f\succsim g$.

**Theorem (Sarin and Wakker 1992).** Suppose $\succsim$ is a weak order on $\mathcal{F}$ that satisfies Savage's axioms on unambiguous acts, monotonicity on all events (if $x\succsim y$, paying $x$ instead of $y$ on an event, ambiguous or not, gives a weakly better act, so $E\subseteq F$ implies $F\succsim^{b}E$), cumulative dominance, and the richness condition that each event is equally likely as some unambiguous event. Then there are a utility $u:X\to\mathbb{R}$, unique up to positive affine transformation, and a unique capacity $\nu$ on $\Sigma$ whose restriction to $\mathcal{U}$ is a finitely additive convex-ranged probability, such that $f\mapsto\int u(f)\,d\nu$ (Choquet) represents $\succsim$.

## Expansion

- Apply Savage's theorem on unambiguous acts to obtain $u$ and a probability $P$ on $\mathcal{U}$.
- For each event $E$ choose an unambiguous $A$ with equal betting value and set $\nu(E)=P(A)$. Monotonicity on all events makes $\nu$ increasing under inclusion. Cumulative dominance alone does not: with only two outcomes it just repeats the comparison of bets.
- Use cumulative dominance to show each act is indifferent to an unambiguous act with the same decumulative $\nu$-distribution.
- Evaluate that act by subjective expected utility, which equals the Choquet integral of $u(f)$.

## Depends on

- [Schmeidler integral representation without additivity](schmeidler-integral-representation.md)

## Proof depends on

- [Schmeidler integral representation without additivity](schmeidler-integral-representation.md)

## Sources

- [Sarin and Wakker (1992), A Simple Axiomatization of Nonadditive Expected Utility, Econometrica 60](https://doi.org/10.2307/2951521)
