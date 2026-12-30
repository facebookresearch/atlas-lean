# Runaway with a saturating preference tends to an equilibrium

Let $G,B,\omega>0$ and $\theta\in\mathbb R$ with $G\le2\omega^2$, and let $\psi\colon\mathbb R\to\mathbb R$ be continuously differentiable, odd and bounded, $|\psi|\le K$, with $\psi'>0$ and with $\psi'$ strictly decreasing on $[0,\infty)$, for instance $\psi(y)=K\tanh(ay/K)$. Put $a=\psi'(0)$. For real trait and preference means $z_t,y_t$ let

$$
\binom{z_{t+1}-z_t}{y_{t+1}-y_t}=\tfrac12\binom GB u_t,\qquad u_t=\psi(y_t)-\frac{z_t-\theta}{\omega^2}.
$$

This is the [linear preference–trait model](runaway-criterion-in-a-linear-model-of-female-pr.md) with the selection $ay$ exerted by the preference $y$ replaced by a bounded function of $y$.

1. The equilibria are the points of the curve $z=\theta+\omega^2\psi(y)$. Along every trajectory $Bz_t-Gy_t$ is constant, $z_t$ and $y_t$ are monotone in the same direction, and $(z_t,y_t)$ converges to an equilibrium. In particular $|z_t-\theta|\le\max(|z_0-\theta|,\omega^2K)$ for all $t$.
2. If $aB\le G/\omega^2$, then every line $Bz-Gy=c$ contains exactly one equilibrium, and all trajectories on this line converge to it.
3. If $aB>G/\omega^2$, there is exactly one $y_c>0$ with $\psi'(y_c)=G/(B\omega^2)$. The equilibria with $|y|<y_c$ are unstable: every trajectory that starts on the line $Bz-Gy=c$ through such a point, near the point but not at it, converges to an equilibrium with $|y|>y_c$. An equilibrium with $|y|>y_c$ attracts all trajectories that start near it on its line. The line through $(\theta,0)$ contains exactly three equilibria, and a trajectory on it with $y_0>0$ converges to the one with $y>0$.

So the condition $aB>G/\omega^2$, under which the linear model runs away without bound, here means that the trait and the preference leave a neighbourhood of an unstable equilibrium together and tend to another equilibrium, where the trait is at a distance of at most $\omega^2K$ from its optimum $\theta$.

## Depends on

None.

## Proof depends on

None.

## Expansion

A good expansion gives a page to the reduction to an increasing map of the line, whose trajectories are monotone, and one to the shape of the curve of equilibria.

## Related topics

- [Stability and runaway in a linear preference–trait model](runaway-criterion-in-a-linear-model-of-female-pr.md)

## Sources

- The model is defined here, and the statement is derived here.
