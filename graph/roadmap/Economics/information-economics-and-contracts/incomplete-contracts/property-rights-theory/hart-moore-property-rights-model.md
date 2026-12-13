# Hart–Moore property-rights model

In the property-rights model of Grossman, Hart and Moore, parties make relationship-specific investments before they trade. The terms of trade cannot be fixed in an enforceable contract in advance and are set by bargaining after the investments are sunk, whereas **ownership** of physical assets is contractible. Ownership confers the residual rights of control over an asset, which determine what each party can obtain with the asset if bargaining breaks down.

**Coalitional model.** There is a finite set $I=\lbrace 1,\dots,n\rbrace$ of agents and a finite set $K$ of physical assets. Agent $i$ chooses an investment $e_i\in[0,\bar e_i]$ in her human capital at private cost $C_i(e_i)$, where $C_i$ is twice differentiable, increasing and strictly convex with $C_i(0)=0$; write $e=(e_1,\dots,e_n)$. For a coalition $S\subseteq I$ with access to a set of assets $B\subseteq K$, $V(S,B\mid e)\ge 0$ is the value that $S$ can generate on its own, with $V(\emptyset,B\mid e)=0$. The function $V(S,B\mid\cdot)$ is differentiable and concave, and

$$
v^i(S,B\mid e)=\frac{\partial V(S,B\mid e)}{\partial e_i}
$$

is agent $i$'s marginal return on investment in $S$. Hart and Moore assume that $v^i(S,B\mid e)=0$ whenever $i\notin S$; that investments are complementary, $\partial v^i(S,B\mid e)/\partial e_j\ge 0$ for $j\ne i$; that $V$ is superadditive, $V(S,B\mid e)\ge V(S',B'\mid e)+V(S\setminus S',B\setminus B'\mid e)$ for $S'\subseteq S$ and $B'\subseteq B$; and that marginal returns increase with the coalition and its assets:

$$
v^i(S,B\mid e)\ge v^i(S',B'\mid e)\quad\text{for all } S'\subseteq S\text{ and } B'\subseteq B.
$$

**Ownership.** An **ownership allocation** is a map $\alpha\colon I\to 2^{K}$ whose values are pairwise disjoint with union $K$, so that each asset is owned by exactly one agent, and a coalition $S$ controls the assets $\alpha(S)=\bigcup_{i\in S}\alpha(i)$. Hart and Moore (1990) allow general control structures $\alpha\colon 2^I\to 2^K$ satisfying coalition monotonicity and exclusivity; every one-owner allocation $\alpha(S)=\bigcup_{i\in S}\alpha(i)$ is such a control structure, and the constructive reassignments for indispensable agents and strictly complementary assets in Hart and Moore (1990; MIT Working Paper No. 495, May 1988, Section 3, Propositions 5 and 7) map one-owner allocations to one-owner allocations. This page restricts attention to one-owner allocations for $n$ agents (the two-agent one-owner benchmark is treated in Hart 1995, Chapter 2 and Bolton and Dewatripont 2005, Chapter 11).

**Bargaining and investment.** After the investments are sunk, the agents bargain efficiently and agent $i$ receives her Shapley value $\pi_i(\alpha\mid e)$ in the coalitional game $S\mapsto V\bigl(S,\alpha(S)\mid e\bigr)$, given by [Shapley's formula](../../../../GameTheory/cooperative-games/shapley-value/shapley-formula.md) as

$$
\pi_i(\alpha\mid e)=\sum_{S\ni i}p(S)\Bigl[V\bigl(S,\alpha(S)\mid e\bigr)-V\bigl(S\setminus\lbrace i\rbrace,\alpha(S\setminus\lbrace i\rbrace)\mid e\bigr)\Bigr],\qquad p(S)=\frac{(|S|-1)!\,(n-|S|)!}{n!}.
$$

Agent $i$'s **marginal private return** on investment is $\partial\pi_i(\alpha\mid e)/\partial e_i$. In the **investment game** each agent $i$ chooses $e_i$ to maximize $\pi_i(\alpha\mid e)-C_i(e_i)$. As in Hart and Moore (1990), assume that for every ownership allocation $\alpha$ the investment game has a unique Nash equilibrium, denoted $e(\alpha)$. The **first best** $e^*$ maximizes $V(I,K\mid e)-\sum_i C_i(e_i)$, and an ownership allocation $\alpha$ is **optimal** if it maximizes $V\bigl(I,K\mid e(\alpha)\bigr)-\sum_i C_i\bigl(e_i(\alpha)\bigr)$ among all ownership allocations.

**Asset and agent types.** Definitions 2 and 3 are the definitions of strictly complementary assets and of an indispensable agent in Hart and Moore (1990; MIT Working Paper No. 495, May 1988, Section 3, before Propositions 7 and 5), and Definition 4 (essential agent) is indispensability to every asset. Definition 1 differs from Hart and Moore's group-level economic independence (MIT Working Paper No. 495, Section 3, Proposition 9). Under Definition 1, splitting two commonly owned independent assets weakly raises every agent's marginal return, and Hart and Moore's welfare monotonicity result (MIT Working Paper No. 495, Section 2, Proposition 0) then gives the welfare comparison. Let $k_1\ne k_2$ and $k$ be assets and $i$ an agent; every equality below is required at every investment profile $e$.

1. **Independent assets.** The assets $k_1$ and $k_2$ are independent if access to either one makes the other irrelevant to every marginal return: $v^j(S,B\mid e)=v^j(S,B\setminus\lbrace k_1\rbrace\mid e)=v^j(S,B\setminus\lbrace k_2\rbrace\mid e)$ for every coalition $S$, every $j\in S$ and every $B\supseteq\lbrace k_1,k_2\rbrace$.

2. **Strictly complementary assets.** The assets $k_1$ and $k_2$ are strictly complementary if each is unproductive without the other: $v^j(S,B\setminus\lbrace k_1\rbrace\mid e)=v^j(S,B\setminus\lbrace k_2\rbrace\mid e)=v^j(S,B\setminus\lbrace k_1,k_2\rbrace\mid e)$ for every coalition $S$, every $j\in S$ and every $B\supseteq\lbrace k_1,k_2\rbrace$.

3. **Indispensable agent.** Agent $i$ is indispensable to the asset $k$ if, in coalitions without $i$, the asset does not affect any marginal return: $v^j(S,B\mid e)=v^j(S,B\setminus\lbrace k\rbrace\mid e)$ for every coalition $S$ with $i\notin S$, every $j\in S$ and every $B\ni k$.

4. **Essential agent.** Agent $i$ is essential if, in coalitions without $i$, no asset affects any marginal return: $v^j(S,B\mid e)=v^j(S,\emptyset\mid e)$ for every coalition $S$ with $i\notin S$, every $j\in S$ and every $B\subseteq K$. Equivalently, $i$ is indispensable to every asset.

## Depends on

- [Shapley's formula](../../../../GameTheory/cooperative-games/shapley-value/shapley-formula.md)

## Sources

- Sanford J. Grossman and Oliver D. Hart, "The Costs and Benefits of Ownership: A Theory of Vertical and Lateral Integration", *Journal of Political Economy* 94(4):691–719, 1986, [doi:10.1086/261404](https://doi.org/10.1086/261404).
- Oliver Hart and John Moore, "Property Rights and the Nature of the Firm", *Journal of Political Economy* 98(6):1119–1158, 1990, [doi:10.1086/261729](https://doi.org/10.1086/261729).
- Oliver Hart, *Firms, Contracts, and Financial Structure*, Oxford University Press, 1995, Chapter 2.
- Patrick Bolton and Mathias Dewatripont, *Contract Theory*, MIT Press, 2005, Chapter 11.
