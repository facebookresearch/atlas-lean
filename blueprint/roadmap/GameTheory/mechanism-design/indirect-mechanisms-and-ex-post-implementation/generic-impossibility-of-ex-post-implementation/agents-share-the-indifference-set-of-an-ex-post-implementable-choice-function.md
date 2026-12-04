# Agents share the indifference set of an ex post implementable choice function

In a [two-agent two-alternative environment](two-agent-two-alternative-environments-with-multidimensional-signals.md) with responsive [relative valuations](relative-valuations-and-indifference-sets.md), let $(\psi, t)$ be a nontrivial ex post incentive compatible mechanism whose relative transfers $\tau^i$ are continuous. Then for every $\hat s \in \operatorname{int} S$ and $i \in \{1, 2\}$, $\mu^i(\hat s) - \tau^i(\hat s^{-i}) = 0$ if and only if $\hat s \in I$. For every $\hat s \in I$, $I^i(\hat s) = \tilde I^i(\hat s)$, a $(d^{-i} - 1)$-dimensional submanifold of $\operatorname{int} S$.

## Proof sketch

If $\mu^i(\hat s) = \tau^i(\hat s^{-i})$, responsiveness gives signals of $i$ arbitrarily close to $\hat s^i$ on either side, where by the taxation principle $k$ and $l$ are chosen, so $\hat s \in I$; if $\mu^i(\hat s) > \tau^i(\hat s^{-i})$, continuity keeps the strict preference, and the choice, near $\hat s$. The description of $I^i(\hat s)$ follows by applying the first part to agent $-i$, and the implicit function theorem gives the manifold.

## Depends on

- [Two-agent two-alternative environments with multidimensional signals](two-agent-two-alternative-environments-with-multidimensional-signals.md)
- [Relative valuations and indifference sets](relative-valuations-and-indifference-sets.md)

## Proof depends on

- [The ex post taxation principle](the-ex-post-taxation-principle.md)

## Sources

- Philippe Jehiel, Moritz Meyer-ter-Vehn, Benny Moldovanu and William R. Zame, "The Limits of ex post Implementation", Econometrica 74(3) (2006), 585–610, doi:10.1111/j.1468-0262.2006.00675.x, Section 3, Lemma 3.2 (pp. 590–591); proof in Section 7.1 (p. 600).
