# Principal–Agent Moral Hazard Model

A **principal–agent moral hazard model** consists of the following data.

- An interval $A\subseteq\mathbb{R}$ of actions available to the agent and a cost of effort $c:A\to\mathbb{R}$.

- A contractible outcome $x$ and, possibly, a further contractible signal $y$, whose joint law depends on the action: for each $a\in A$ the pair $(x,y)$ has density $f(x,y\mid a)$ with respect to a fixed measure, and the support of $f(\cdot\mid a)$ does not depend on $a$.

- A von Neumann–Morgenstern utility $u$ of the agent over money, strictly increasing and strictly concave, so that the agent's payoff from a wage $w$ and an action $a$ is $u(w)-c(a)$, together with a reservation utility $\bar U$.

- A principal who is risk neutral, with payoff $x-w$.

A **contract** is a measurable wage schedule $s(x,y)$, possibly required to respect a lower bound $s\ge\underline s$ on wages. Given $s$, the agent's expected utility from the action $a$ is

$$
U(s,a)=\int u\bigl(s(x,y)\bigr)\,f(x,y\mid a)\,dx\,dy-c(a).
$$

The principal chooses a contract $s$ and an action $a$ to maximize her expected payoff subject to **individual rationality**, $U(s,a)\ge\bar U$, and **incentive compatibility**, $a\in\operatorname*{arg\,max}_{a'\in A}U(s,a')$. The **first-best** problem drops incentive compatibility, as if the action were contractible.

The **first-order approach** replaces incentive compatibility, for a density differentiable in $a$, by the agent's first-order condition $\partial_a U(s,a)=0$; the resulting program is the **relaxed problem**. The first-order approach is **valid** when every solution of the relaxed problem solves the original problem.

The outcome $x$ is a **sufficient statistic for $(x,y)$ with respect to $a$** if there are nonnegative functions $g$ and $h$ with $f(x,y\mid a)=g(x,a)\,h(x,y)$ for all $(x,y)$ and all $a\in A$. The signal $y$ is **informative about $a$** when $x$ is not a sufficient statistic for $(x,y)$ with respect to $a$. When $f$ is differentiable in $a$, with derivative $f_a$, and $a^*\in A$, the signal $y$ is **informative about $a$ at $a^*$** if $f_a(x,y\mid a^*)/f(x,y\mid a^*)$ is not almost everywhere equal to a function of $x$ alone.

For finitely many outcomes $x_1\lt\dots\lt x_m$ with probabilities $p_j(a)$ that are twice differentiable in $a$, write $F_j(a)=p_1(a)+\dots+p_j(a)$. The family satisfies the **monotone likelihood ratio property** (MLRP) if $p_j'(a)/p_j(a)$ is nondecreasing in $j$ for every $a$, and the **convexity of the distribution function condition** (CDFC) if each $F_j$ is convex in $a$.

In a **team** of $n$ agents, agent $i$ chooses an effort $a_i\ge 0$ at private cost $v_i(a_i)$, and output $x(a_1,\dots,a_n)$ is a deterministic function of the effort profile. A **sharing rule** is a profile $s=(s_1,\dots,s_n)$ of functions of output, and it is **budget balanced** if $s_1(x)+\dots+s_n(x)=x$ for every $x$. An effort profile $a^*$ is **efficient** if it maximizes $x(a)-\sum_i v_i(a_i)$.

In the **property-rights model** of Grossman, Hart and Moore, parties make relationship-specific investments before they trade. The terms of trade cannot be fixed in an enforceable contract in advance and are set by bargaining after the investments are sunk, whereas **ownership** of physical assets is contractible. Ownership confers the residual rights of control over an asset, which determine what each party can obtain with the asset if bargaining breaks down.

**Hart–Moore coalitional model.** There is a finite set $I=\lbrace 1,\dots,n\rbrace$ of agents and a finite set $\mathcal{A}$ of physical assets. Agent $i$ chooses an investment $x_i\in[0,\bar x_i]$ in her human capital at private cost $C_i(x_i)$, where $C_i$ is twice differentiable, increasing and strictly convex with $C_i(0)=0$; write $x=(x_1,\dots,x_n)$. For a coalition $S\subseteq I$ with access to the assets $A\subseteq\mathcal{A}$, $V(S,A\mid x)\ge 0$ is the value that $S$ can generate on its own, with $V(\emptyset,A\mid x)=0$. The function $V(S,A\mid\cdot)$ is differentiable and concave, and

$$
v^i(S,A\mid x)=\frac{\partial V(S,A\mid x)}{\partial x_i}
$$

is agent $i$'s marginal return on investment in $S$. Hart and Moore assume that $v^i(S,A\mid x)=0$ whenever $i\notin S$; that investments are complementary, $\partial v^i(S,A\mid x)/\partial x_j\ge 0$ for $j\ne i$; that $V$ is superadditive, $V(S,A\mid x)\ge V(S',A'\mid x)+V(S\setminus S',A\setminus A'\mid x)$ for $S'\subseteq S$ and $A'\subseteq A$; and that marginal returns increase with the coalition and its assets:

$$
v^i(S,A\mid x)\ge v^i(S',A'\mid x)\quad\text{for all } S'\subseteq S\text{ and } A'\subseteq A.
$$

An **ownership allocation** is a map $\alpha\colon I\to 2^{\mathcal{A}}$ whose values are pairwise disjoint with union $\mathcal{A}$, so that each asset is owned by exactly one agent, and a coalition $S$ controls the assets $\alpha(S)=\bigcup_{i\in S}\alpha(i)$. After the investments are sunk, the agents bargain efficiently and agent $i$ receives her Shapley value

$$
B_i(\alpha\mid x)=\sum_{S\ni i}p(S)\Bigl[V\bigl(S,\alpha(S)\mid x\bigr)-V\bigl(S\setminus\lbrace i\rbrace,\alpha(S\setminus\lbrace i\rbrace)\mid x\bigr)\Bigr],\qquad p(S)=\frac{(|S|-1)!\,(n-|S|)!}{n!}.
$$

In the **investment game** each agent $i$ chooses $x_i$ to maximize $B_i(\alpha\mid x)-C_i(x_i)$. As in Hart and Moore (1990), assume that for every ownership allocation $\alpha$ the investment game has a unique Nash equilibrium, denoted $x(\alpha)$. The **first best** maximizes $V(I,\mathcal{A}\mid x)-\sum_i C_i(x_i)$, and an ownership allocation $\alpha$ is **optimal** if it maximizes $V\bigl(I,\mathcal{A}\mid x(\alpha)\bigr)-\sum_i C_i\bigl(x_i(\alpha)\bigr)$ among all ownership allocations.

Definitions 1–4 follow Hart and Moore; Definition 1 is stated in the strong form used for the separate-ownership result. Let $a_m\ne a_n$ and $a$ be assets and $i$ an agent.

1. **Independent assets.** The assets $a_m$ and $a_n$ are independent if access to either one makes the other irrelevant to every marginal return: $v^j(S,A\mid x)=v^j(S,A\setminus\lbrace a_m\rbrace\mid x)=v^j(S,A\setminus\lbrace a_n\rbrace\mid x)$ for every coalition $S$, every $j\in S$ and every $A\supseteq\lbrace a_m,a_n\rbrace$.

2. **Strictly complementary assets.** The assets $a_m$ and $a_n$ are strictly complementary if each is unproductive without the other: $v^j(S,A\setminus\lbrace a_m\rbrace\mid x)=v^j(S,A\setminus\lbrace a_n\rbrace\mid x)=v^j(S,A\setminus\lbrace a_m,a_n\rbrace\mid x)$ for every coalition $S$, every $j\in S$ and every $A\supseteq\lbrace a_m,a_n\rbrace$.

3. **Indispensable agent.** Agent $i$ is indispensable to the asset $a$ if, in coalitions without $i$, the asset does not affect any marginal return: $v^j(S,A\mid x)=v^j(S,A\setminus\lbrace a\rbrace\mid x)$ for every coalition $S$ with $i\notin S$, every $j\in S$ and every $A\ni a$.

4. **Essential agent.** Agent $i$ is essential if, in coalitions without $i$, no asset affects any marginal return: $v^j(S,A\mid x)=v^j(S,\emptyset\mid x)$ for every coalition $S$ with $i\notin S$, every $j\in S$ and every $A\subseteq\mathcal{A}$. Equivalently, $i$ is indispensable to every asset.

## Depends on

- [Von Neumann–Morgenstern expected utility representation](../../choice-and-utility/von-neumann-morgenstern-expected-utility-theorem/exists-is-expected-utility-representatio-2-2.md)

## Sources

- Bengt Holmström, "Moral Hazard and Observability", *The Bell Journal of Economics* 10(1):74–91, 1979, [doi:10.2307/3003320](https://doi.org/10.2307/3003320).
- Bengt Holmström, "Moral Hazard in Teams", *The Bell Journal of Economics* 13(2):324–340, 1982, [doi:10.2307/3003457](https://doi.org/10.2307/3003457).
- William P. Rogerson, "The First-Order Approach to Principal-Agent Problems", *Econometrica* 53(6):1357–1367, 1985, [doi:10.2307/1913212](https://doi.org/10.2307/1913212).
- Sanford J. Grossman and Oliver D. Hart, "The Costs and Benefits of Ownership: A Theory of Vertical and Lateral Integration", *Journal of Political Economy* 94(4):691–719, 1986, [doi:10.1086/261404](https://doi.org/10.1086/261404).
- Oliver Hart and John Moore, "Property Rights and the Nature of the Firm", *Journal of Political Economy* 98(6):1119–1158, 1990, [doi:10.1086/261729](https://doi.org/10.1086/261729).
