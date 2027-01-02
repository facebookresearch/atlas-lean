# Abreu-Sen necessary condition for SPE implementation

Abreu and Sen found a chain condition, condition $\alpha$, that every social choice correspondence implementable in subgame-perfect equilibrium must satisfy, and showed that with at least three agents it is also sufficient when combined with no veto power; for mechanisms with finitely many stages the chains also need a common bound on their length.

**Setting.** Use the framework of [subgame-perfect implementation](subgame-perfect-implementation.md) with a social choice correspondence $F$. For $B\subseteq A$, an outcome $b\in B$ is maximal in $B$ for agent $i$ at $\phi$ if $b\,R_i(\phi)\,c$ for all $c\in B$; write $F(\Theta)=\bigcup_\theta F(\theta)$.

- **Condition $\alpha$.** There is a set $B$ with $F(\Theta)\subseteq B\subseteq A$ such that for all $\theta,\phi\in\Theta$ and every $a\in F(\theta)\setminus F(\phi)$ there are agents $j(0),\dots,j(l)$ and outcomes $a_0=a,a_1,\dots,a_{l+1}\in B$ with: (i) $a_k\,R_{j(k)}(\theta)\,a_{k+1}$ for $k=0,\dots,l$; (ii) $a_{l+1}\,P_{j(l)}(\phi)\,a_l$; (iii) for $k=0,\dots,l$, $a_k$ is not maximal in $B$ for $j(k)$ at $\phi$; (iv) if $a_{l+1}$ is maximal in $B$ at $\phi$ for every agent other than $j(l)$, then $l=0$ or $j(l-1)\ne j(l)$. The chains are *bounded* if they can be chosen so that one number bounds $l$ for all $\theta$, $\phi$ and $a$; for finite $\Theta$ and $A$ this is always so.
- **No veto power relative to $B$.** If at state $\theta$ an outcome $a\in B$ is maximal in $B$ for at least $n-1$ agents, then $a\in F(\theta)$. For the sufficiency direction use the same $B$ as in condition $\alpha$.

**Theorem (Abreu and Sen 1990).** (a) For $n\ge 2$, every social choice correspondence implementable in subgame-perfect equilibrium by a finite-stage mechanism satisfies condition $\alpha$. (b) If $n\ge 3$ and $F$ satisfies condition $\alpha$ with bounded chains and no veto power relative to the same set $B$, then $F$ is implementable in subgame-perfect equilibrium:

$$
g\bigl(\mathrm{SPE}(\Gamma,\theta)\bigr)=F(\theta)\qquad\text{for every }\theta\in\Theta .
$$

**Remark.** In (b) the bound cannot be left out. Let $n=3$ and $A=B=\{0,1,2,\dots\}$. At $\theta$ all agents prefer larger numbers, except that agent $1$ prefers $k$ to $k+1$ for every even $k$ and agent $2$ prefers $k$ to $k+1$ for every odd $k$. For $m\ge0$ the state $\phi_m$ differs from $\theta$ only in that the agent who prefers $m$ to $m+1$ at $\theta$ now prefers $m+1$ to $m$. Let $F(\theta)=\{0\}$ and $F(\phi_m)=\{m+1\}$. No outcome is maximal for any agent, so no veto power and clauses (iii) and (iv) hold. Condition $\alpha$ holds with the chain $0,1,\dots,m+1$ from $\theta$ to $\phi_m$ and with the chain $m+1,m$ from $\phi_m$ to every other state. But no mechanism with finitely many stages implements $F$. Suppose that one with $H$ stages does, take an equilibrium at $\theta$, whose outcome is $0$, and consider the histories at which at most one agent has deviated from it at each stage. No deviation pays at $\theta$, so each one raises the outcome of the continuation by at most $1$, and after these histories the outcome is at most $H$. For $m>H$ all agents compare the numbers up to $H$ at $\phi_m$ as they do at $\theta$. So the same actions at these histories, together with an equilibrium for $\phi_m$ in every subgame that begins when two or more agents have deviated at the same stage for the first time, form an equilibrium at $\phi_m$. Its outcome is $0$, which is not in $F(\phi_m)$.

## Depends on

- [Subgame-perfect implementation](subgame-perfect-implementation.md)

## Proof depends on

None.

## Expansion

- Necessity: take $B$ to be the set of outcomes reachable in the implementing mechanism; since $a\in F(\theta)$ is not an SPE outcome at $\phi$, the profile that is an SPE at $\theta$ is not one at $\phi$: in some subgame, possibly off the equilibrium path, some agent strictly gains at $\phi$ by deviating. No profitable deviation on the path itself is needed.
- Tracing the induced continuation play backward from that subgame to the equilibrium path gives the agents $j(k)$ and outcomes $a_k$; subgame perfection at $\theta$ gives clause (i), and the profitable deviation at $\phi$ gives clause (ii). For (iii) and (iv) the subgame has to be chosen and the chain shortened suitably. A profitable deviation alone does not give them, since it can itself occur in another equilibrium at $\phi$, for example when a single agent chooses between two outcomes and prefers a different one at each state.
- Sufficiency: build a mechanism with an announcement stage, a chain-following challenge phase restricted to $B$, and integer games whose equilibria are controlled by clauses (iii), (iv) and no veto power.

## Sources

- [Abreu and Sen, Subgame perfect implementation: A necessary and almost sufficient condition, Journal of Economic Theory 50 (1990), 285-299](https://doi.org/10.1016/0022-0531(90)90003-3)
