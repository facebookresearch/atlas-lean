# Grewal-Glover theorem: local identifiability of dynamical systems is characterized by a rank condition on output sensitivities

Local identifiability of a parametrized dynamical system follows from full rank of the matrix of output sensitivities to the parameters, and fails when that matrix has constant deficient rank near the parameter.

Let $x'=f(x,u,\theta)$, $y=h(x,u,\theta)$, $x(0)=x_0(\theta)$ depend smoothly on $\theta$ in an open set $\Theta\subseteq\mathbb R^p$. For admissible inputs $u$ and times $t$, let $S(t,u;\theta)=\partial y(t,u;\theta)/\partial\theta$ be the output sensitivity matrix. $\theta_0$ is locally identifiable if there is a neighbourhood of $\theta_0$ in which no other $\theta$ gives the same output for all admissible inputs and times.

**Theorem (Grewal and Glover, 1976).** Under the hypotheses above, if the stacked sensitivities $\{S(t,u;\theta_0)\}_{t,u}$ have rank $p$, then $\theta_0$ is locally identifiable; conversely, if they have constant rank $r<p$ for all $\theta$ near $\theta_0$, then $\theta_0$ is not locally identifiable:

$$
\operatorname{rank}\bigl[S(t,u;\theta_0)\bigr]_{t,u}=p\ \implies\ \theta_0\ \text{locally identifiable}.
$$

For linear time-invariant systems the condition reduces to full column rank of the Jacobian, with respect to $\theta$, of the Markov parameters $CA^kB$ (or of the transfer-function coefficients).

## Depends on

None.

## Proof depends on

- [Constant rank theorem](../../../../Analysis/calculus-in-normed-spaces/constant-rank-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Local identifiability of state-space models and output sensitivity functions.
2. Rank criterion via the inverse function theorem applied to finitely many outputs.
3. Converse by the constant rank theorem: a curve of indistinguishable parameters.
4. Specialization to linear time-invariant systems through Markov parameters.

## Sources

- [M. S. Grewal and K. Glover, *Identifiability of linear and nonlinear dynamical systems*, IEEE Transactions on Automatic Control 21(6) (1976), 833-837.](https://doi.org/10.1109/TAC.1976.1101375)
