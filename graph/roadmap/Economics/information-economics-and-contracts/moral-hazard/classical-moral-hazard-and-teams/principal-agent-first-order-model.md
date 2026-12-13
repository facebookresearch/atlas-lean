# Principal–agent problem and the first-order approach

A **principal–agent moral hazard problem** consists of the following data.

- An interval $A\subseteq\mathbb{R}$ of actions available to the agent and a cost of effort $c:A\to\mathbb{R}$.

- A contractible real outcome $x$ and a further contractible signal $y$ with values in a measurable space $Y$, together with a $\sigma$-finite measure $\nu$ on the space $\mathbb{R}\times Y$ of outcome–signal pairs. For each $a\in A$ the pair $(x,y)$ has density $f(x,y\mid a)$ with respect to $\nu$, and the set on which $f(\cdot\mid a)$ is positive does not depend on $a$. A model without a further signal takes $Y$ to be a single point, and finitely many outcomes correspond to $\nu$ being counting measure on a finite set.

- A von Neumann–Morgenstern utility $u$ of the agent over money, strictly increasing and strictly concave, so that the agent's payoff from a wage $w$ and an action $a$ is $u(w)-c(a)$, together with a reservation utility $\bar U$.

- A principal who is risk neutral, with payoff $x-w$.

A **contract** is a measurable wage schedule $s(x,y)$, possibly required to respect a lower bound $s\ge\underline s$ on wages. Given $s$, the agent's expected utility from the action $a$ is

$$
U(s,a)=\int u\bigl(s(x,y)\bigr)\,f(x,y\mid a)\,d\nu(x,y)-c(a),
$$

and the principal's expected payoff is $\int\bigl(x-s(x,y)\bigr)\,f(x,y\mid a)\,d\nu(x,y)$.

The principal chooses a contract $s$ and an action $a$ to maximize her expected payoff subject to **individual rationality**, $U(s,a)\ge\bar U$, and **incentive compatibility**, $a\in\operatorname*{arg\,max}_{a'\in A}U(s,a')$. The **first-best** problem drops incentive compatibility, as if the action were contractible.

The **first-order approach** replaces incentive compatibility, for a density differentiable in $a$, by the agent's first-order condition $\partial_a U(s,a)=0$; the resulting program is the **relaxed problem**. The first-order approach is **valid** when every solution of the relaxed problem solves the original problem.

## Sources

- Bengt Holmström, "Moral Hazard and Observability", *The Bell Journal of Economics* 10(1):74–91, 1979, [doi:10.2307/3003320](https://doi.org/10.2307/3003320), Section 2 (sharing rules when the payoff alone is observed) and Section 4 (sharing rules based on additional information).
- William P. Rogerson, "The First-Order Approach to Principal-Agent Problems", *Econometrica* 53(6):1357–1367, 1985, [doi:10.2307/1913212](https://doi.org/10.2307/1913212), Section 2 (the model) and Section 3 (the first-order approach).
