# Equivalence of Bayesian and dominant-strategy implementation

Gershkov, Goeree, Kushnir, Moldovanu and Shi showed that in standard environments with linear utilities and independent one-dimensional private types, Bayesian incentive compatibility costs nothing: every Bayesian incentive-compatible mechanism has a dominant-strategy counterpart delivering the same interim utilities and expected surplus.

**Setting.** There are $n\ge 1$ agents and a finite set $K$ of social alternatives. Agent $i$ has a private type $t_i\in[\underline t_i,\overline t_i]$, drawn independently with a positive density, and utility

$$
t_i\,a_i(k)+b_i(k)+m_i
$$

for alternative $k$ and transfer $m_i$, with fixed $a_i,b_i:K\to\mathbb{R}$; lotteries over $K$ are evaluated in expectation. A mechanism maps reports measurably to a lottery over $K$ and transfers; it is Bayesian incentive compatible (BIC) if all interim expectations are finite and truth-telling is optimal at the interim stage for every type, and dominant-strategy incentive compatible (DIC) if truth-telling is optimal against every report profile of the others.

**Theorem (Gershkov, Goeree, Kushnir, Moldovanu and Shi 2013).** For every BIC mechanism there is a DIC mechanism that gives every agent the same interim expected utility at every type and generates the same ex ante expected social surplus.

## Depends on

None.

## Proof depends on

None.

## Expansion

- By the envelope theorem each interim utility of a BIC mechanism is determined, up to a constant, by the interim expected values $\mathbb{E}_{t_{-i}}[a_i(k(t))]$, which must be nondecreasing in $t_i$. The ex post payments are not determined.
- An extension of the Gutmann–Kemperman–Reeds–Shepp theorem shows that a joint distribution with given monotone conditional expectations can be rearranged so that each agent's allocation is monotone in its own type pointwise, while preserving all one-agent marginal expectations and the distribution of alternatives.
- Choosing transfers by the pointwise envelope formula makes the new mechanism DIC; it reproduces the interim allocations, hence the interim utilities, and preserves expected surplus.

## Sources

- [Gershkov, Goeree, Kushnir, Moldovanu and Shi, On the equivalence of Bayesian and dominant strategy implementation, Econometrica 81 (2013), publication record](https://cris.huji.ac.il/en/publications/on-the-equivalence-of-bayesian-and-dominant-strategy-implementati/)
