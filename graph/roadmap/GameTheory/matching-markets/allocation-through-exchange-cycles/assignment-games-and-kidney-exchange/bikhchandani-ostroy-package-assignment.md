# The package assignment model

Efficient allocation of packages corresponds to linear programs whose duals are prices; nonlinear personalized prices always support efficiency, and Vickrey payoffs are equilibrium payoffs iff buyers are substitutes.

**Setting.** A seller has a finite set $\Omega$ of items and the buyers in a finite set $N$ have valuations $v_i:2^\Omega\to\mathbb{R}_{\ge0}$ with $v_i(\emptyset)=0$ and quasilinear utility. Let $W(T)$ be the maximum total value of allocating items to buyers in $T\subseteq N$. Prices may be linear (item prices), nonlinear and anonymous (a price for each package), or nonlinear and personalized (a price for each buyer and package). A Walrasian equilibrium for a price class is an allocation and prices in that class at which each buyer demands her package and the seller's revenue is maximized among allocations.

**Theorem (Bikhchandani and Ostroy 2002).** (i) For each price class there is a linear relaxation of the efficient-allocation problem whose dual variables are prices of that class, and a Walrasian equilibrium with such prices exists iff the relaxation has an integral optimal solution; equilibrium prices are then the optimal dual solutions. (ii) The relaxation for nonlinear personalized prices always has an integral optimal solution, so such equilibria always exist. (iii) The Vickrey payoff vector $u_i=W(N)-W(N\setminus\{i\})$ is a Walrasian equilibrium payoff vector for nonlinear personalized package prices if and only if buyers are substitutes:

$$
W(N)-W(N\setminus T)\ge\sum_{i\in T}\big(W(N)-W(N\setminus\{i\})\big)\qquad\text{for all }T\subseteq N.
$$

## Expansion

- Write the three relaxations and their duals, and identify complementary slackness with the equilibrium conditions.
- For personalized prices, use variables indexed by whole allocations, making the relaxation integral.
- Show that the Vickrey payoff vector, together with the seller payoff $W(N)$ minus the sum of the buyer payoffs, belongs to an optimal dual solution exactly when buyers are substitutes, and that it is then the best for every buyer among the optimal dual solutions. Feasibility for the dual is no test, since every nonnegative vector of buyer payoffs is feasible with a large enough seller payoff. Without the condition an optimal dual solution that is best for every buyer at once need not exist.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Bikhchandani and Ostroy, The Package Assignment Model, Journal of Economic Theory 107 (2002), 377-406](https://doi.org/10.1006/jeth.2001.2957)
