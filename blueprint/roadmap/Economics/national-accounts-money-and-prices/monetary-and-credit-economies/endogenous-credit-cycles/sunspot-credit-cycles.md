# Sunspot cycles of the debt limit

In the [credit economy with limited commitment](credit-economy-with-limited-commitment.md), let a sunspot $s_t \in \{1, 2\}$ follow a
Markov chain with $\Pr(s_{t+1} = 1 \mid s_t = 1) = \xi_1$ and $\Pr(s_{t+1} = 2 \mid s_t = 2) = \xi_2$, and let debt limits $\phi_{s,t}$ and
contracts depend on the state. A *sunspot equilibrium* is a pair of nonnegative bounded sequences $(\phi_{1,t}, \phi_{2,t})_{t\ge1}$, with the
model's contract rule applied to $\phi_{s,t}$ in each state, solving

$$\phi_{1,t-1} = \xi_1f(\phi_{1,t}) + (1 - \xi_1)f(\phi_{2,t}),\qquad \phi_{2,t-1} = \xi_2f(\phi_{2,t}) + (1 - \xi_2)f(\phi_{1,t});$$

it is *proper* if $\phi_{1,t} \ne \phi_{2,t}$ for some $t$.

Suppose there is a unique positive steady state $\phi_s$ and $f$ is differentiable at $\phi_s$. If $f'(\phi_s) < -1$, there are $\xi_1, \xi_2$ with $\xi_1 + \xi_2 < 1$ such that the economy has a proper sunspot equilibrium whose debt limits $\phi_1 < \phi_2$ depend only on the state and lie in a neighbourhood of $\phi_s$, with Markov transitions $\Pr(s_{t+1} = 1 \mid s_t = 1) = \xi_1$ and $\Pr(s_{t+1} = 2 \mid s_t = 2) = \xi_2$.

## Depends on

- [Credit economy with limited commitment](credit-economy-with-limited-commitment.md)

## Proof depends on

None.

## Sources

- C. Gu, F. Mattesini, C. Monnet and R. Wright, "Endogenous credit cycles", *Journal of Political Economy* 121(5):940–965, 2013, <https://doi.org/10.1086/673472>:
    - Section III: the sunspot construction, equation (20), Definition 2 and Proposition 5;
    - Appendix A: proof of Proposition 5.
