# Bilateral contracting with externalities

A principal can offer contracts to $N$ agents. Her trade with agent $i$ is $x_i \in X_i$, where $X_i$ is a compact subset
of $\mathbb{R}_+$ containing $0$, and $x = (x_1, \dots, x_N) \in X_1 \times \dots \times X_N$ is the trade profile. Agent
$i$'s payoff is $u_i(x) - t_i$ and the principal's is $f(x) + \sum_i t_i$, where $t_i \in \mathbb{R}$ is agent $i$'s
transfer to the principal; each agent's default is $(x_i, t_i) = (0, 0)$.

Externalities are *positive* [*negative*] at a profile $\hat x$ if for every agent $i$, $u_i(\hat x_i, x_{-i})$ is
nondecreasing [nonincreasing] in $x_{-i}$; they are positive [negative] if they are so at every profile. Externalities
are *increasing* [*decreasing*] if for every $i$ and all $x_i, x'_i \in X_i$ with $x'_i > x_i$, the difference
$u_i(x'_i, x_{-i}) - u_i(x_i, x_{-i})$ is nondecreasing [nonincreasing] in $x_{-i}$, and *strictly* so if the difference
is strictly increasing [strictly decreasing]; here $x_{-i}$ is ordered componentwise.

The following conditions are used: *Condition D*, either $X_i = [0, \bar x_i]$ for all $i$ or
$X_i = \{kz : k = 0, 1, \dots, k_i\}$ for all $i$, for a common $z > 0$; *Condition W*,
$f(x) + \sum_i u_i(x) = W\bigl(\sum_i x_i\bigr)$ for a function $W$; and *Condition I*, $X_i = X$ for all $i$, and for every
profile $x$ and permutation $\pi$ of the agents, writing $x_\pi = (x_{\pi(1)}, \dots, x_{\pi(N)})$,
$u_i(x_\pi) = u_{\pi(i)}(x)$ for all $i$ and $f(x_\pi) = f(x)$.

A *contract* with agent $i$ is a pair $(x_i, t_i) \in X_i \times \mathbb{R}$. In the contracting game the principal first offers
each agent $i$ a menu $S_i \subseteq X_i \times \mathbb{R}$ of contracts containing the null contract $(0, 0)$; then each agent,
having observed all the menus, chooses a contract from his menu, the menus being the agents' strategy sets in the induced
game. An outcome $(x, t)$ is *implementable* [*uniquely implementable*] if for some menu profile $(S_i)$ it is a Nash
equilibrium [the unique Nash equilibrium] of the induced game, and *implementable with nondiscrimination* if moreover
$S_i = S$ for all $i$ for a single menu $S$.

## Depends on

- [Pure-strategy Nash equilibrium](../../../../GameTheory/not-yet-classified/part-02/strategic-game/is-nash.md)

## Proof depends on

None.

## Sources

- I. Segal, "Coordination and discrimination in contracting with externalities: divide and conquer?", *Journal of Economic Theory* 113(2):147–181, 2003, <https://doi.org/10.1016/S0022-0531(03)00114-5>, Section 2.1 (the model, Definitions 1 and 2, Conditions D, W and I) and Section 2.3 (contracts, menus
  and implementability).
