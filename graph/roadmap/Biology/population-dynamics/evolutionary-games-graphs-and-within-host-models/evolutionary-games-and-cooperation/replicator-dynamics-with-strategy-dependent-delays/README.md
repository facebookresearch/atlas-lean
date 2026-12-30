# Replicator dynamics with strategy-dependent delays

In a symmetric game with payoff rows $(a,b)$ and $(c,d)$ for strategies $C$ and $D$, offspring of players using strategy $i$ appear after a delay $\tau_i$. Let $p_i(t)$ and $U_i(t)$ be the number and average payoff of those players at time $t$. The [population equations](../is-solution-of-population.md) describe $p_C$ and $p_D$. The [frequency and size equations](../is-solution.md) describe the share $x$ playing $C$ and the total population $p=p_C+p_D$.

Let $\tau_M=\max\{\tau_C,\tau_D\}$. For nonnegative payoffs and delays, [well-posedness](../well-posed.md) holds for continuous histories $\varphi_x,\varphi_p$ on $[-\tau_M,0]$ with $0\le\varphi_x\le 1$, $\varphi_p\ge 0$ and $\varphi_p(0)>0$. The unique solution satisfies $0\le x(t)\le 1$ and $p(t)>0$ for $t\ge 0$.

A [stationary frequency](../is-stationary-frequency.md) stays constant from time zero for some history and population trajectory. For nonnegative delays and a frequency $\bar x\in(0,1)$:

- With equal delays and nonnegative average payoff to $C$ at $\bar x$, stationarity is equivalent to being a [rest point of the undelayed dynamics](../is-stationary-frequency-iff-is-rest-poin.md), where the two strategies [earn equal payoffs](../../../replicator-dynamics/is-rest-point-iff.md). If $d<b<a<c$, this means $\bar x=(b-d)/(b-d+c-a)$.
- With unequal delays and both average payoffs positive at $\bar x$, [stationarity is equivalent](../is-stationary-frequency-iff.md) to $F(\bar x)=0$ for the [stationary-state function](../stationary-function.md) $F$. Each such zero gives an [exponential solution](../is-solution-stationary.md) with $p(t)=p_0 e^{\bar\lambda t}$ for $p_0\ne 0$. For any solution with this frequency the [growth rate](../growth-rate.md) $\bar\lambda$ determines [growth or extinction](../stationary.md): $|p(t)|\to\infty$ if $\bar\lambda>0$ and $p(t)\to 0$ if $\bar\lambda<0$. Changing a delay or adding a constant to a payoff column [can change the zeros](../stationary-function-examples.md).

For the stag hunt with payoff rows $(a,0)$ and $(\beta a,\beta a)$, $a>0$, $0<\beta<1$ and unequal delays $\tau_C\ge 0$, $\tau_D>0$, the [unique positive zero](../stag-hunt-stationary-frequency.md) of $F$ is given in terms of the [principal branch of the Lambert function](../../../../../Analysis/special-functions/elementary-transcendental-functions/lambert-w-function/exists-unique-lambert-map-preimage.md). It is an interior stationary frequency if it is below $1$. A [positive growth rate](../stag-hunt-one-lt-of-growth-rate-pos.md) there requires $a\beta>1$ and hence $a>1$.

## Related result

- [Delay-induced shift and uniqueness of the interior stationary state](delay-induced-shift-and-uniqueness-of-the-interior-stationary-state.md)

## Remarks

The source's claims beyond the statement above.

Miękisz and Bodnar state no sign condition on the payoffs. By their Proposition 1, non-negative initial functions $\varphi_x$ and $\varphi_p$ that are continuous on $[-\tau_M, 0)$ give the system ((5), (7)) with initial conditions (8) exactly one solution, non-negative, defined on all of $[0, +\infty)$ (Section II.A). The statement takes the initial functions continuous on $[-\tau_M,0]$, where the initial conditions (8) are given, while Proposition 1 asks for continuity on $[-\tau_M,0)$. In their model $x$ is the share of the population that plays C, $x=p_C/p$, the frequency equation divides by $p(t)$, and the payoffs enter the update $p_i(t+\varepsilon)=(1-\varepsilon)p_i(t)+\varepsilon p_i(t-\tau_i)U_i(t-\tau_i)$ as offspring; the conditions $0\le\varphi_x\le 1$, $\varphi_p(0)>0$ and $a,b,c,d\ge 0$ of the statement make these presuppositions explicit. Without them the conclusion fails (derived here).

Their Proposition 2 gives the solution $x(t)=\bar x$, $p(t)=p_0e^{\bar\lambda t}$ with $p_0$ unquantified (Section II.B); their $p$ counts all the players (Section II.A). They define $F$ by (13), and study its zeros in (0, 1) (Section II.B); its logarithm and real powers of $ax+b(1-x)$ and $cx+d(1-x)$ presuppose that both are positive.

They give the stag-hunt formula (17) with no condition on $\tau_D$ (Section III.A); the formula divides by $\tau_D$.

In the appendix (Subsection 1, General results for Snowdrift-type games) they write that, unlike the case with no time delays or with equal ones (i.e. $\tau_C = \tau_D$), shifting one column of a payoff matrix by a constant, or scaling the whole matrix, moves the interior stationary states and may even alter how many there are. Read for every payoff matrix, this fails (derived here).

## Sources

- J. Miękisz and M. Bodnar, *Evolution of populations with strategy-dependent time delays*, Phys. Rev. E 103 (2021), 012414, <https://doi.org/10.1103/PhysRevE.103.012414>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:2102.03823v1.
- J. Miękisz and M. Bodnar, *Evolution of populations with strategy-dependent time delays*, arXiv:2102.03823v1 (2021), Section II.A (Proposition 1), Section II.B (Proposition 2), Section III.A (stag-hunt formula), Section III.B (Snowdrift game, Example 1) and Appendix, Subsection 1, <https://doi.org/10.48550/arXiv.2102.03823>.
