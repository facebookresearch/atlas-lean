# Mean-square projected Bellman error

In the linear TD setting let $D=\operatorname{diag}(d_1,\ldots,d_N)$. Write $R_s$ for
the mean reward on a transition started at $s$ under the target policy, with the mean
taken from the transition and reward laws, not by conditioning on a draw of probability
zero. Assume the reward of a draw has a finite mean, so that $R_s$ is finite whenever
$d_s>0$; where $d_s=0$, let $R_s$ be any real number. The Bellman operator on state
values $v\in\mathbb R^N$ is $Tv=R+\gamma Pv$.

Suppose $C=\Phi^\top D\Phi$ is nonsingular. The projection onto the representable
values, weighted by $d$, is $\Pi=\Phi C^{-1}\Phi^\top D$. A TD fixed point is a
parameter $\theta$ satisfying $V_\theta=\Pi T V_\theta$. The mean-square projected
Bellman error measures the discrepancy in this equation:

$$
\operatorname{MSPBE}(\theta)=\|V_\theta-\Pi T V_\theta\|_D^2,
\qquad \|u\|_D^2=u^\top D u=\sum_{s=1}^N d_s u_s^2.
$$

Both $\Pi$ and $\|\cdot\|_D$ apply $D$, so neither $\Pi TV_\theta$, the TD fixed point
equation nor the objective depends on the values $R_s$ with $d_s=0$.

## Depends on

- [Off-policy sampling for linear temporal-difference learning](off-policy-linear-td-sampling.md)
- [Stochastic matrix](../../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Inverse of a square matrix](../../../../../LinearAlgebra/matrix-algebra/invertible-matrices/inv.md)

## Proof depends on

None.

## Sources

- R. S. Sutton, H. R. Maei, D. Precup, S. Bhatnagar, D. Silver, C. Szepesvári and E. Wiewiora, [*Fast Gradient-Descent Methods for Temporal-Difference Learning with Linear Function Approximation*](https://icml.cc/2009/papers/546.pdf), ICML 2009, conference PDF, §3, Bellman operator before (3), linear projection and (4) and (5); §4, first feature moment identity.
