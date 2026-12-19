# Allocation of decision authority

When a decision cannot be contracted on, a contract can still assign the right to make it. This page defines the game in which formal authority is allocated, parties acquire information, communicate, and the holder of authority decides, and it distinguishes formal from real authority.

**Setting.** Two players, a principal $P$ and an agent $A$, face a nonempty finite set $D$ of decisions together with a default $d_0\notin D$ whose payoff is normalized to $0$ for both. A state $\omega$ determines payoffs $\pi_P(d,\omega)$ and $\pi_A(d,\omega)$ for $d\in D$. Each player $i$ chooses an effort $e_i\in[0,1]$ at cost $g_i(e_i)$, with $g_i$ convex, $g_i(0)=0$, and learns $\omega$ with probability $e_i$, independently across players; otherwise the player learns nothing.

**Definition (Authority-allocation game).** Stage $0$: a contract assigns formal authority $a\in\{P,A\}$, the identity of the player entitled to choose $d$; monetary transfers, if any, cannot depend on $d$. Stage $1$: players choose efforts simultaneously. Stage $2$: each player may recommend a decision to the other. Stage $3$: the holder of formal authority chooses $d\in D\cup\{d_0\}$. The solution concept is perfect Bayesian equilibrium.

**Definition (Formal and real authority).** Formal authority is the contractual right $a$. A player has real authority in a realization if the decision implemented is the one that player selected or recommended, so a player without formal authority has real authority when the holder rubber-stamps that player's recommendation.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Aghion and Tirole (1997), Formal and Real Authority in Organizations, Journal of Political Economy 105, 1–29](https://doi.org/10.1086/262063)
