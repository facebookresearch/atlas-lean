# Every SCF is SPE-implementable with a transferable private good

When preferences are quasilinear in money and any two states are told apart by some agent's relative valuation of two decisions, every social choice function can be implemented in subgame-perfect equilibrium by a simple finite-stage mechanism that uses fines off the equilibrium path.

**Setting.** In the framework of [subgame-perfect implementation](subgame-perfect-implementation.md), there are two agents and a finite product of own-type sets $\Theta_1\times\Theta_2$, with the realized profile common knowledge among them. An outcome $(d,t_1,t_2)$ gives agent $i$ utility $u_i(d,\theta_i)+t_i$, with unrestricted transfers $t_i\in\mathbb R$. For every $i$ and distinct $s_i,t_i\in\Theta_i$, some decisions $d,d'$ satisfy $u_i(d,s_i)-u_i(d',s_i)\ne u_i(d,t_i)-u_i(d',t_i)$. Off-path transfers need not balance.

**Theorem (Moore and Repullo 1988, §5, finite-type case).** Every social choice function on this product of types is implementable in subgame-perfect equilibrium by a finite-stage mechanism. Finiteness allows a common fine large enough for the finitely many target and test outcomes.

**Construction.** The two types are elicited one after the other. For distinct $s_i,t_i\in\Theta_i$ separation and quasilinearity yield outcomes $x,y$ such that agent $i$ strictly prefers $x$ to $y$ at type $s_i$ and $y$ to $x$ at type $t_i$. Agent $i$ announces a type $s_i$. The other agent, the challenger, accepts it or claims a different type $t_i$. After a challenge agent $i$, and not the challenger, chooses between $x$ and $y$ and the game ends; agent $i$ pays a large fine in either case, and the challenger receives this amount if $i$ chose $y$ and pays it if $i$ chose $x$. If the announcement is true, $i$ chooses $x$ and the challenger is fined; if it is false and the claim is the true type, $i$ chooses $y$ and the challenger is rewarded. When both announcements are accepted, the outcome is $f$ at the announced profile. These histories and payments are complete, so in every subgame-perfect equilibrium the true types are announced and accepted, and $f(\theta)$ results.

## Depends on

- [Subgame-perfect implementation](subgame-perfect-implementation.md)

## Proof depends on

None.

## Sources

- [Moore and Repullo, Subgame Perfect Implementation, Econometrica 56 (1988)](https://doi.org/10.2307/1911364)
