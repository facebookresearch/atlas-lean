# Asymmetric first-price auctions with affiliated signals

One object is sold to $N \ge 2$ bidders. Bidder $i$ observes a signal $s_i \in [0, 1]$, the signals having joint density $f$ on $[0, 1]^N$, and submits a bid from $B_i = \{l\} \cup [r_i, \infty)$ with $l < r_i$; the highest bid above $l$ wins, ties broken uniformly, and the winner with bid $b_i$ at signal profile $s$ gets $u_i(b_i, s)$ while others get $0$. The assumptions are, for every bidder $i$:

- **A.1** $u_i$ is measurable, bounded in $s$ for each bid and continuous in the bid; there is $\tilde b \ge r_i$ with $u_i(b_i, s) < 0$ for all $b_i > \tilde b$ and all $s$; $u_i(b_i, s)$ is nondecreasing in $s_{-i}$ and strictly increasing in $s_i$; and $u_i(\bar b_i, s) - u_i(b_i, s)$ is nondecreasing in $s$ whenever $\bar b_i > b_i \ge r_i$.
- **A.2** $f$ is measurable and strictly positive, and the signals are affiliated: $f(s \vee s') f(s \wedge s') \ge f(s) f(s')$ for all $s, s'$.

A pure strategy is a measurable bid function $b_i : [0, 1] \to B_i$; $V_i(b_i, b_{-i} \mid s_i)$ is bidder $i$'s interim payoff from bid $b_i$ when the others use $b_{-i}$, and a *monotone pure-strategy equilibrium* is a pure-strategy equilibrium in nondecreasing bid functions.

## Depends on

None.

## Proof depends on

None.

## Sources

- Philip J. Reny and Shmuel Zamir, "On the Existence of Pure Strategy Monotone Equilibria in Asymmetric First-Price Auctions", Econometrica 72(4) (2004), 1105–1125, doi:10.1111/j.1468-0262.2004.00527.x, Section 2, Assumptions A.1–A.2 (pp. 1107–1109).
