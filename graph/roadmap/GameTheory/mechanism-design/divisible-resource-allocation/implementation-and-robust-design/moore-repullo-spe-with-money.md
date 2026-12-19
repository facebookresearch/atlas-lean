# Every SCF is SPE-implementable with a transferable private good

When preferences are quasilinear in money and any two states are told apart by some agent's relative valuation of two decisions, every social choice function can be implemented in subgame-perfect equilibrium by a simple finite-stage mechanism that uses fines off the equilibrium path.

**Setting.** In the framework of [subgame-perfect implementation](subgame-perfect-implementation.md), there are two agents and a finite product of own-type sets $\Theta_1\times\Theta_2$, with the realized profile common knowledge among them. An outcome $(d,t_1,t_2)$ gives agent $i$ utility $u_i(d,\theta_i)+t_i$, with unrestricted transfers $t_i\in\mathbb R$. For every $i$ and distinct $s_i,t_i\in\Theta_i$, some decisions $d,d'$ satisfy $u_i(d,s_i)-u_i(d',s_i)\ne u_i(d,t_i)-u_i(d',t_i)$. Off-path transfers need not balance.

**Theorem (Moore and Repullo 1988, §5, finite-type case).** Every social choice function on this product of types is implementable in subgame-perfect equilibrium by a finite-stage mechanism. Finiteness allows a common fine large enough for the finitely many target and test outcomes.

**Construction.** For each ordered pair $\theta\ne\phi$ separation and quasilinearity yield an agent $j$ and two outcomes $x,y$ such that $j$ strictly prefers $x$ to $y$ at $\theta$ and $y$ to $x$ at $\phi$, and transfers can shift $x$ below $f(\theta)$ for $j$ at $\theta$. Agents announce states in sequence; a challenger of an announcement $\theta$ who claims $\phi$ lets agent $j$ choose between $x$ and $y$, with fines on the challenger when $j$ picks $x$ and rewards when $j$ picks $y$. A truthful challenge succeeds and a false one is fined, so in every subgame-perfect equilibrium the true state is announced unchallenged and $f(\theta)$ results.

## Depends on

- [Subgame-perfect implementation](subgame-perfect-implementation.md)

## Proof depends on

None.

## Sources

- [Moore and Repullo, Subgame Perfect Implementation, Econometrica 56 (1988)](https://doi.org/10.2307/1911364)
