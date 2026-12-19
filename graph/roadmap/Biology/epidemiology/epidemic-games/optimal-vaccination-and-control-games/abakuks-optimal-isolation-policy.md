# Abakuks's optimal isolation policy for an epidemic

For the general stochastic epidemic in which infectives can be isolated at a cost, the policy minimizing expected total cost is of threshold type: isolate all present infectives when the number of susceptibles exceeds a critical value and do not isolate otherwise.

Let $(X_t,Y_t)$ be the Markov SIR process with susceptibles $X$ and infectives $Y$, infection rate $\beta XY$ and removal rate $\gamma Y$, $\beta,\gamma>0$, started at $(x_0,y_0)$ with $x_0,y_0\ge 1$. At any time the controller may isolate all current infectives at cost $c>0$ per isolated individual, ending the epidemic, while each new infection costs $1$. A policy is a stopping rule $\tau$ for the isolation decision.

**Theorem (Abakuks, 1973).** Under the hypotheses above, an optimal policy minimizing expected total cost exists and is of threshold form: there is a critical number $\xi\ge 0$ such that it is optimal to isolate at the first time

$$
\tau^*=\inf\{t\ge 0:\ X_t>\xi\},
$$

(and never if no such time occurs), with $\xi$ determined by comparing the expected future infections from continuing with the isolation cost $c$; in the large-population limit the threshold converges to that of the corresponding deterministic problem.

## Depends on

None.

## Proof depends on

- [Bellman fixed point and the principle of optimality](../../../../Economics/macroeconomic-models/dynamic-and-stochastic-macroeconomics/recursive-dynamic-programming/bellman-fixed-point-and-principle-of-optimality.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Controlled Markov SIR process and the optimal stopping formulation of isolation.
2. Dynamic programming equations and monotonicity of the value function in susceptibles.
3. Threshold structure of the optimal policy and its deterministic limit.

## Sources

- [A. Abakuks, *An optimal isolation policy for an epidemic*, Journal of Applied Probability 10 (1973), 247-262](https://doi.org/10.2307/3212343)
