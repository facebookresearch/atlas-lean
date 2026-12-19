# Grossman–Hart two-step principal–agent program

With finitely many outcomes, the moral-hazard problem splits into a convex cost minimization in utility space for each action and a maximization of benefit minus cost over actions; optima exist, and risk aversion makes the second-best loss positive.

**Setting.** Outcomes $q_1<\dots<q_n$, a finite action set $A$, and probabilities $\pi_i(a)>0$ for all $i$ and $a$. The agent's utility is $v(I)-\psi(a)$ with $v:(\underline{I},\infty)\to\mathbb{R}$ continuous, strictly increasing, strictly concave and $v(I)\to-\infty$ as $I\downarrow\underline{I}$; let $h=v^{-1}$ on $\mathcal{V}=v((\underline{I},\infty))$. The reservation utility $\bar U$ satisfies $\bar U+\psi(a)\in\mathcal{V}$ for all $a$. The principal is risk neutral with benefit $B(a)=\sum_i\pi_i(a)q_i$.

**Theorem (Grossman and Hart 1983).** For $a\in A$ let

$$
C(a)=\min_{v_1,\dots,v_n\in\mathcal{V}}\sum_{i=1}^n\pi_i(a)h(v_i)\quad\text{s.t.}\quad\sum_i\pi_i(a)v_i-\psi(a)\ge\bar U,\quad\sum_i\pi_i(a)v_i-\psi(a)\ge\sum_i\pi_i(a')v_i-\psi(a')\ \ \forall a'\in A,
$$

with $C(a)=+\infty$ when the constraints are infeasible. Then:

1. Whenever the constraint set is nonempty the minimum is attained at a unique utility vector; every action minimizing $\psi$ is implementable.
2. A second-best action maximizing $B(a)-C(a)$ exists, and paying $h(v_i)$ in outcome $i$ is an optimal contract.
3. If every first-best action, i.e. every maximizer of $B(a)-h(\bar U+\psi(a))$, satisfies $\psi(a)>\min_{A}\psi$, then the second-best value is strictly below the first-best value.

## Expansion

- Rewrite the problem in utility levels $v_i=v(I_i)$: the objective is convex since $h$ is convex, and all constraints are linear.
- Obtain existence from coercivity of the objective on the feasible set using full support, and uniqueness from strict convexity of $h$.
- Since $A$ is finite, the outer maximization over implementable actions attains its supremum.
- For part 3, a first-best action costlier than a minimum-cost action cannot be implemented by a constant wage; a nonconstant utility vector with full support costs strictly more than $h(\bar U+\psi(a))$ by strict Jensen.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Grossman and Hart (1983), An Analysis of the Principal-Agent Problem, Econometrica 51, 7–45](https://doi.org/10.2307/1912246)
