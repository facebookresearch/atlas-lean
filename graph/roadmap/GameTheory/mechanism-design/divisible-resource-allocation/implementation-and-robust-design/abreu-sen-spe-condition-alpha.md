# Abreu-Sen necessary condition for SPE implementation

Abreu and Sen found a chain condition, condition $\alpha$, that every social choice correspondence implementable in subgame-perfect equilibrium must satisfy, and showed that with at least three agents it is also sufficient when combined with no veto power.

**Setting.** Use the framework of [subgame-perfect implementation](subgame-perfect-implementation.md) with a social choice correspondence $F$. For $B\subseteq A$, an outcome $b\in B$ is maximal in $B$ for agent $i$ at $\phi$ if $b\,R_i(\phi)\,c$ for all $c\in B$; write $F(\Theta)=\bigcup_\theta F(\theta)$.

- **Condition $\alpha$.** There is a set $B$ with $F(\Theta)\subseteq B\subseteq A$ such that for all $\theta,\phi\in\Theta$ and every $a\in F(\theta)\setminus F(\phi)$ there are agents $j(0),\dots,j(l)$ and outcomes $a_0=a,a_1,\dots,a_{l+1}\in B$ with: (i) $a_k\,R_{j(k)}(\theta)\,a_{k+1}$ for $k=0,\dots,l$; (ii) $a_{l+1}\,P_{j(l)}(\phi)\,a_l$; (iii) for $k=0,\dots,l$, $a_k$ is not maximal in $B$ for $j(k)$ at $\phi$; (iv) if $a_{l+1}$ is maximal in $B$ at $\phi$ for every agent other than $j(l)$, then $l=0$ or $j(l-1)\ne j(l)$.
- **No veto power relative to $B$.** If at state $\theta$ an outcome $a\in B$ is maximal in $B$ for at least $n-1$ agents, then $a\in F(\theta)$. For the sufficiency direction use the same $B$ as in condition $\alpha$.

**Theorem (Abreu and Sen 1990).** (a) For $n\ge 2$, every social choice correspondence implementable in subgame-perfect equilibrium by a finite-stage mechanism satisfies condition $\alpha$. (b) If $n\ge 3$ and $F$ satisfies condition $\alpha$ and no veto power, then $F$ is implementable in subgame-perfect equilibrium:

$$
g\bigl(\mathrm{SPE}(\Gamma,\theta)\bigr)=F(\theta)\qquad\text{for every }\theta\in\Theta .
$$

## Depends on

- [Subgame-perfect implementation](subgame-perfect-implementation.md)

## Proof depends on

None.

## Expansion

- Necessity: take $B$ to be the set of outcomes reachable in the implementing mechanism; since $a\in F(\theta)$ is not an SPE outcome at $\phi$, the equilibrium path at $\theta$ contains a first node where some agent strictly gains at $\phi$ by deviating.
- Tracing the induced continuation play backward from that node gives the agents $j(k)$ and outcomes $a_k$; subgame perfection at $\theta$ gives clause (i), the profitable deviation at $\phi$ gives clause (ii), and the requirement that the deviation itself be part of no equilibrium gives (iii) and (iv).
- Sufficiency: build a mechanism with an announcement stage, a chain-following challenge phase restricted to $B$, and integer games whose equilibria are controlled by clauses (iii), (iv) and no veto power.

## Sources

- [Abreu and Sen, Subgame perfect implementation: A necessary and almost sufficient condition, Journal of Economic Theory 50 (1990), 285-299](https://doi.org/10.1016/0022-0531(90)90003-3)
