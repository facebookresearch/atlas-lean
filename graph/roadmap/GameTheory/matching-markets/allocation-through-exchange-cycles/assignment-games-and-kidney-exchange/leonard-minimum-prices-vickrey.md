# Leonard: minimum Walrasian prices are Vickrey payments

In the assignment model, buyers' payoffs at minimum Walrasian prices equal their marginal contributions, so minimum prices coincide with Vickrey payments and truth-telling is dominant for buyers.

**Setting.** An assignment game with buyers $B$, sellers $S$, surpluses $a_{ij}\ge0$ and worth $w$. For $i\in B$ write $w_{-i}=w((B\setminus\{i\})\cup S)$. The Vickrey mechanism chooses an optimal assignment for reported surpluses and gives buyer $i$ the payoff $w(B\cup S)-w_{-i}$.

**Theorem (Leonard 1983).** The buyer-optimal core point $(\bar u,\underline v)$ satisfies

$$
\bar u_i=w(B\cup S)-w_{-i}\qquad\text{for every }i\in B.
$$

Equivalently, at the minimum Walrasian prices each buyer pays her Vickrey payment. Consequently the mechanism selecting an optimal assignment with minimum Walrasian prices is strategy-proof for buyers.

## Expansion

- Every core point gives $u_i\le w(B\cup S)-w_{-i}$, since the other agents' payoffs must cover $w_{-i}$.
- Construct a core point attaining this bound for all buyers at once, using the lattice join of core points that are individually optimal for each buyer.
- Strategy-proofness follows from the Vickrey payoff formula.

## Depends on

- [Assignment game](assignment-game-model.md)

## Proof depends on

- [Lattice structure of the assignment game core](shapley-shubik-core-lattice.md)

## Sources

- Leonard, Elicitation of Honest Preferences for the Assignment of Individuals to Positions, Journal of Political Economy 91 (1983), 461-479. Related record for the underlying model: [Shapley and Shubik, The assignment game I: The core, International Journal of Game Theory 1 (1971), 111-130](https://doi.org/10.1007/bf01753437)
