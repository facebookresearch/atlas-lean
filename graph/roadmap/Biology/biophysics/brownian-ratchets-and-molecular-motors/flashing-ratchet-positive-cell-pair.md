# Positive stationary pair on the unit cell

Let $\psi:\mathbb R\to\mathbb R$ be smooth and $1$-periodic, and let $\nu_1,\nu_2>0$ be constant switching rates out of states 1 and 2, respectively. Take period, friction and diffusivity all equal to one, potentials $\psi$ and $0$, and zero load.

There is exactly one **strictly positive** classical stationary pair. That is, there is exactly one pair of $1$-periodic $C^2$ functions $P_1,P_2:\mathbb R\to(0,\infty)$ with

$$
\begin{aligned}
-P_1''-(\psi' P_1)' + \nu_1 P_1 - \nu_2 P_2 &= 0,\\
-P_2'' + \nu_2 P_2 - \nu_1 P_1 &= 0
\end{aligned}
$$

on $\mathbb R$ and $\int_0^1 (P_1+P_2)\,dx=1$. Uniqueness here is among positive pairs with this normalization.

## Depends on

- [Stationary pair for a two-state flashing ratchet](flashing-ratchet-stationary-pair.md) with $U=\psi$, $\omega_{12}=\nu_1$ and $\omega_{21}=\nu_2$.
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md) at every finite order for $\psi$ on $\mathbb R$.

## Proof depends on

- [Existence of a variational solution](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/exists-variational-solution.md) for the Lax–Milgram step once a bounded coercive form is available.
- [Krein–Rutman theorem for continuous functions](../../../Analysis/operator-theory/spectral-theory/krein-rutman.md) for the nonnegative eigenvector step.

## Expansion

Give a coercive weak formulation of the shifted periodic problem. Construct its solution operator on continuous functions and verify compactness, positivity and the spectral-radius hypothesis. The linked Krein–Rutman theorem gives a nonnegative eigenvector. The argument also needs classical regularity, strict positivity in both components, uniqueness up to scale, and identification of the stationary eigenvalue.

## Sources

- S. Mirrahimi and P. E. Souganidis, [*A homogenization approach for the motion of motor proteins*](https://arxiv.org/abs/1201.3747v1), *Nonlinear Differential Equations and Applications* 20 (2013), 129–147. See (2), Lemma 2.1 and Appendix A, step 1, (46)–(48), step 2 on uniqueness up to scale, and step 3 on $H(0)=0$. Take dimension one, the paper's tilt parameter $p=0$ and constant rates in its smooth periodic cell problem.
