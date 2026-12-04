# Quadratic veto bargaining and its static delegation problem

In a [sequential veto bargaining game](sequential-veto-bargaining-games.md), suppose that $u$ is concave, that $u_V(a, v) = -(v - a)^2 + v^2$, and that $F$ has interval support $[\underline v, \bar v]$ and a density bounded away from $0$ and $\infty$ on it. In the *static problem*, a mechanism is a measurable map $m$ from $[\underline v, \bar v]$ to lotteries over actions with finite mean and variance; it is incentive compatible if every type prefers $m(v)$ to every $m(v')$, and individually rational if every type prefers $m(v)$ to action $0$, with $v \mapsto \mathbb E_{m(v)}[u(a)]$ integrable. The *commitment payoff* $U(F)$ is the largest value of $\int \mathbb E_{m(v)}[u(a)]\,dF(v)$ over such mechanisms. A *delegation set* $A \subseteq \mathbb{R}$ lets Vetoer pick any action in $A \cup \{0\}$. **Assumption 1** holds if some interval delegation set $[c^*, 1]$, $c^* \in [0, 1]$, solves the static problem.

For $\underline v \le v_1 \le v_2 \le \bar v$, $F_{[v_1, v_2]}$ is $F$ conditioned on $[v_1, v_2]$. Proposer *approximately achieves his commitment payoff for a belief* $G$ if for every $\varepsilon > 0$ there is $\underline\delta < 1$ such that for all $\delta > \underline\delta$ some continuation equilibrium from belief $G$ gives Proposer at least $U(G) - \varepsilon$. **EqmExists** is the presumption that an equilibrium exists for every $\delta$ and every belief in this class of distributions. With $\underline v^+ = \max\{0, \underline v\}$, the *full-delegation payoff* is

$$
\underline U(F) = \int_{\underline v}^{2\underline v^+} u(2\underline v^+)\,dF(v) + \int_{2\underline v^+}^{1} u(v)\,dF(v) + \int_1^{\max\{\bar v, 1\}} u(1)\,dF(v),
$$

the static payoff of the delegation set $[2\underline v^+, 1]$. A *skimming equilibrium* is one in which every on-path nonnegative offer is accepted by an upper set of the remaining Vetoer types.

## Depends on

- [Sequential veto bargaining games](sequential-veto-bargaining-games.md)

## Proof depends on

None.

## Sources

- S. Nageeb Ali, Navin Kartik and Andreas Kleiner, "Sequential Veto Bargaining With Incomplete Information", Econometrica 91(4) (2023), 1527–1562, doi:10.3982/ECTA20658, Sections 4–4.3 (pp. 1534–1537) and Section 5.1 (p. 1540).
