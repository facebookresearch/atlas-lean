# Payoff environments and social choice correspondences

There is a finite set of agents $1, \dots, I$. Agent $i$ has a finite set $\Theta_i$ of *payoff types*, and $\Theta = \Theta_1 \times \dots \times \Theta_I$. There is a set $Y$ of outcomes, and agent $i$ has a utility function $u_i : Y \times \Theta \to \mathbb{R}$, so one agent's payoff may depend on the other agents' payoff types. A *social choice correspondence* is a map $F$ from $\Theta$ to the nonempty subsets of $Y$: at payoff type profile $\theta$ the planner wants an outcome in $F(\theta)$.

In a *quasilinear environment*, $Y = Y_0 \times \mathbb{R}^I$, agent $i$'s utility is $u_i((y_0, y_1, \dots, y_I), \theta) = v_i(y_0, \theta) + y_i$, and there is a function $f_0 : \Theta \to Y_0$ with

$$
F(\theta) = \{(y_0, y_1, \dots, y_I) \in Y : y_0 = f_0(\theta)\}.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Dirk Bergemann and Stephen Morris, "Robust Mechanism Design", Econometrica 73(6) (2005), 1771–1813, doi:10.1111/j.1468-0262.2005.00638.x, Section 2.1 (p. 1775).
