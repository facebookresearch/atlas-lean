# Epstein–Zhang subjective probabilities on unambiguous events

When unambiguous events are defined from preference itself, a preference satisfying the Epstein–Zhang axioms is probabilistically sophisticated on unambiguous acts, with a unique convex-ranged probability on the unambiguous events.

**Setting.** Let $S$ be a state space with all subsets as events, $X$ outcomes and $\mathcal{F}$ the simple acts, with a weak order $\succsim$. An event $T$ is unambiguous if, roughly, for disjoint subevents $A,B$ of $T^{c}$ the ranking of acts that swap outcomes on $A$ and $B$ in the complement of $T$, with the rest of that complement fixed, is independent of the common outcome assigned on $T$, and the complementary test, with $T$ and $T^{c}$ exchanged, holds too; the precise condition is the one of the paper. Let $\mathcal{A}$ be the class of unambiguous events; unambiguous acts are $\mathcal{A}$-measurable.

**Theorem (Epstein and Zhang 2001).** If $\succsim$ satisfies the axioms of the paper, then $\mathcal{A}$ is closed under complements and disjoint unions, and there is a unique probability $p$ on $\mathcal{A}$, convex-ranged in the sense that for $A\in\mathcal{A}$ and $r\in[0,1]$ some $B\subseteq A$ in $\mathcal{A}$ has $p(B)=rp(A)$, such that on unambiguous acts

$$
f\succsim g\iff V(p\circ f^{-1})\ge V(p\circ g^{-1})
$$

for a function $V$ on simple distributions monotone in first-order stochastic dominance.

## Expansion

- Show the preference-defined class of unambiguous events is closed under complements and disjoint unions.
- Define a comparative likelihood on unambiguous events and verify the qualitative-probability and fineness conditions.
- Obtain the unique convex-ranged probability and show unambiguous acts are ranked through their induced distributions.

## Depends on

- [Probabilistic sophistication](probabilistic-sophistication.md)

## Proof depends on

- [Machina–Schmeidler probabilistic sophistication theorem](machina-schmeidler-sophistication.md)

## Sources

- [Epstein and Zhang (2001), Subjective Probabilities on Subjectively Unambiguous Events, Econometrica 69](https://doi.org/10.1111/1468-0262.00193)
