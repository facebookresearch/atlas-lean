# Support enumeration

## Simultaneous choice: check every deviation

Two firms set prices before seeing the other's price. Who moves? What prices can each choose? What does each earn at **every** pair of prices, including a tie? Answering those questions gives a strategic game: players, action sets, and one payoff function per player on the set of action profiles. Changing the action from price to quantity changes the game: compare [Bertrand price competition](../../../Economics/imperfect-competition/bertrand-duopoly/is-bertrand-nash-marginal-cost.md) with [Cournot quantity competition](../../../Economics/imperfect-competition/cournot-duopoly/is-cournot-nash.md). These are model-building examples, not applications of a finite-action theorem to a continuum of prices.

**Dominance or best response?** A strictly dominated action earns less than an alternative against *every* opponent profile. A best response maximizes payoff against *one specified* opponent choice or distribution. In a two-player table, mark row's highest payoff in each column and column's highest in each row, including all ties. A cell with both marks is a pure Nash equilibrium: neither player can gain by changing alone. Weak dominance allows ties, so indiscriminately deleting weakly dominated actions can lose equilibria. For example, if column is indifferent everywhere, and row earns $(1,0)$ from Up and $(1,1)$ from Down against Left and Right respectively, (Up, Left) is an equilibrium even though Down weakly dominates Up.

**Matching pennies.** Row earns $1$ for matching heads or tails, $-1$ otherwise; column earns the negative. At each of the four cells the loser can switch and win. Yet if column plays heads with probability $q$, row earns $2q-1$ from heads and $1-2q$ from tails. Indifference gives $q=1/2$; the same calculation gives row's heads probability $p=1/2$. Both pure actions, hence any mixture, return zero against a fair coin. If one side were pure the other's best reply would be uniquely pure, which we already ruled out. Thus the [unique mixed equilibrium](../nash-s-theorem/matching-pennies-has-no-pure-nash-equilibrium.md) survives the failure of every pure candidate.

**Support worksheet.** For two payoff matrices $A,B$, guess nonempty sets of actions used by row and column. Solve for probability vectors $x,y$ with positive entries on their actual supports, zero elsewhere and total mass one. Each used row earns the same $u$ against $y$; each used column earns the same $v$ against $x$. Now test **all** rows $(Ay)_i\le u$ and **all** columns $(B^\mathsf{T}x)_j\le v$. This works because a mixed deviation is a weighted average of pure deviations. Repeat for all support pairs (including singletons); degeneracy can give a whole set of solutions, not just a single point. The [support system](support-system.md) also permits redundant zero-weight indices in an enumerated set.

*Trap to try:* Add a third row, Pass, to matching pennies. Against either column it pays $(1/2,0)$. Does the old solution survive? Heads and tails are still indifferent at zero against the fair coin, but Pass earns $1/2$. The candidate fails even though the indifference equations and both normalizations hold. Conversely, an unused action tied at the equilibrium payoff is allowed: Nash forbids profitable deviations, not ties.

**Two different existence arguments.** A linear program optimizes a linear objective subject to linear inequalities. In a finite two-player zero-sum game with nonempty action sets and row-payoff matrix $A$, maximize a guaranteed payoff $t$ over row distributions $x$, requiring $\sum_i x_i A_{ij}\ge t$ for every column. Its dual minimizes a ceiling $s$ over column distributions $y$, requiring $\sum_j A_{ij}y_j\le s$ for every row. For any feasible pair, $t\le x^\mathsf{T}Ay\le s$. [Strong duality gives equal attained optima](../von-neumann-s-minimax-theorem/zero-sum-value-as-a-linear-program.md), the [minimax value](../von-neumann-s-minimax-theorem/matrix-game-minimax.md). In matching pennies the two fair coins certify $t=s=0$. With rational inputs, polynomial-time LP algorithms apply. Two different payoff matrices generally do **not** form this primal-dual pair.

For general finite games, think of a mixed action as a point of a simplex: nonnegative weights summing to one. A **fixed point** of a map is a point it sends to itself. For finitely many players, each with finitely many nonempty actions, form the product of their simplices. At a profile, add to each action's weight its positive payoff gain over the player's current expected payoff (zero if there is no gain), then renormalize each player's weights. This continuous map sends the nonempty compact convex product into itself. Brouwer supplies a fixed point. At least one used action earns no more than the player's average; its positive weight stays fixed after normalization only if the sum of added gains is zero. So no pure or mixed deviation improves payoff. [Nash (1951), Theorem 1](../nash-s-theorem/exists-is-mixed-nash.md) gives existence, not uniqueness, a convergence rate, or an efficient search procedure.

Reading: Osborne and Rubinstein, *A Course in Game Theory* (1994), §§2.1–2.5, 3.1, 4.2–4.3 ([contents](https://www.economics.utoronto.ca/osborne/cgt/TOC.HTM)).

## Support enumeration references

- [Support system](support-system.md)
- [Real Matrix](real-matrix.md)
- [Supports](supports.md)
- [Support Pairs](support-pairs.md)
- [Support Witness](support-witness.md)
- [Support Oracle](support-oracle.md)
- [Laws of an exact oracle at the game `(A, B)`](lawful.md)
- [Support enumeration](support-enumeration.md)
- [Matching Pennies A](matching-pennies-a.md)
- [Matching Pennies B](matching-pennies-b.md)
- [Matching Pennies Oracle](matching-pennies-oracle.md)

- [The column level is the column player's expected payoff](bilin-payoff-eq-col-level.md)

- [The row level is the row player's expected payoff](bilin-payoff-eq-row-level.md)

- [Col](col.md)

- [Level](level.md)

- [Row](row.md)

- [Total](total.md)

- [Coefficient bound](abs-int-matrix-le.md)

- [Abs int Rhs le](abs-int-rhs-le.md)

- [Card col](card-col.md)

- [Card row](card-row.md)

- [Common Den](common-den.md)

- [Decode U](decode-u.md)

- [Decode V](decode-v.md)

- [Decode X](decode-x.md)

- [Decode Y](decode-y.md)

- [Decode encode](decode-encode.md)

- [Enc Matrix](enc-matrix.md)

- [Enc Matrix map int Cast](enc-matrix-map-int-cast.md)

- [Enc Matrix map rat Cast](enc-matrix-map-rat-cast.md)

- [Enc Matrix mul Vec](enc-matrix-mul-vec.md)

- [Forward direction](enc-matrix-mul-vec-encode.md)

- [Enc Rhs](enc-rhs.md)

- [Enc Rhs rat Cast](enc-rhs-rat-cast.md)

- [Encode](encode.md)

- [Encode nonneg](encode-nonneg.md)

- [Nash's theorem for bimatrix games](exists-is-bimatrix-nash-2.md)

- [Rational equilibria exist](exists-rat-is-bimatrix-nash.md)

- [Rational equilibria](exists-rat-is-bimatrix-nash-of-is-bimatr.md)

- [Real-to-rational bridge](exists-rat-support-system-of-real.md)

- [Short rational Nash equilibria](exists-short-rat-is-bimatrix-nash.md)

- [Short rational solutions of support systems](exists-short-support-system.md)

- [Four mul rows mul cols le size](four-mul-rows-mul-cols-le-size.md)

- [Int Matrix](int-matrix.md)

- [Forward feasibility with integer data](int-matrix-mul-vec-encode.md)

- [Int Rhs](int-rhs.md)

- [Row Val](row-val.md)

- [Scale Int](scale-int.md)

- [Bit length of a difference](size-sub-le.md)

- [Reverse direction](support-system-decode.md)

- [Reverse feasibility with integer data](support-system-decode-int.md)
