# Weitzman Pandora's box reservation-index rule

In Pandora's problem the optimal policy is an index rule: open boxes in decreasing order of their reservation indices and stop as soon as the best prize in hand is at least the highest index among the unopened boxes.

**Setting.** The Pandora sequential search problem with independent prizes $X_i\sim F_i$, $\mathbb{E}|X_i|<\infty$, costs $c_i\ge 0$, fallback $x_0$, free recall and no discounting. The reservation index $\sigma_i$ solves $\mathbb{E}[(X_i-\sigma_i)^+]=c_i$, with $\sigma_i=\operatorname{ess\,sup}X_i$ when $c_i=0$.

**Theorem (Weitzman 1979).** Let $y$ be the best value in hand, initially $x_0$, and $U$ the set of unopened boxes. The following policy is optimal:

- selection: if a box is opened next, it is one in $\arg\max_{i\in U}\sigma_i$, ties broken arbitrarily;
- stopping: stop as soon as

    $$
    y\ge\max_{i\in U}\sigma_i ,
    $$

    or $U=\emptyset$.

## Depends on

- [Pandora sequential search problem](pandora-sequential-search-problem.md)

## Proof depends on

- [Pandora sequential search problem](pandora-sequential-search-problem.md)

## Expansion

- With a single box the net gain from opening is $\mathbb E[(X_i-y)^+]-c_i$. It is strictly positive exactly when $y<\sigma_i$; at equality one can stop, and if $c_i=0$ one can also stop without loss for every $y$ above a finite index.
- Use the random capped prize $\min(X_i,\sigma_i)$. Independence makes the expected excess $\mathbb E[(X_i-\sigma_i)^+]$ equal to the expected cost conditional on deciding to open box $i$. The expected maximum capped prize over all boxes and $x_0$ thus bounds every policy's expected net payoff.
- The index policy attains this bound because it never stops while an unopened index exceeds $y$ and opens in decreasing index order, so it collects the maximum surrogate.
- An interchange argument on adjacent openings confirms that the order is optimal.

## Sources

- Martin L. Weitzman, Optimal search for the best alternative, Econometrica 47(3) (1979), 641-654: [doi:10.2307/1910412](https://doi.org/10.2307/1910412)
