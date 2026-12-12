# Optimal control of the Fokker–Planck equation of a stochastic SIR model

**Model.** For real parameters $b,\delta,\beta,\gamma$, a controlled SIR model has three controls:
a reduction $\alpha(t)$ of infectivity, an extra removal rate $\eta(t)$ of infected individuals,
and a vaccination rate $v(t)$ of susceptible individuals. For $x=(S,I)$ and
$u=(\alpha,\eta,v)$, define

$$
F(x,u)=\left(b-(1-\alpha)\beta SI-(v+\delta)S,
 (1-\alpha)\beta SI-(\gamma+\eta+\delta)I\right).
$$

Let $\sigma_1(x,u)=\sigma_S(x,u)$ and $\sigma_2(x,u)=\sigma_I(x,u)$ be the two noise-intensity
functions. With $X=(S,I)$ and a two-dimensional Brownian motion $W$,

$$
dX=F(X,u)\,dt+\operatorname{diag}(\sigma_1(X,u),\sigma_2(X,u))\,dW.
$$

Equivalently,

$$
dS=\bigl(b-(1-\alpha)\beta SI-(v+\delta)S\bigr)dt+\sigma_S\,dW_1,
$$

$$
dI=\bigl((1-\alpha)\beta SI-(\gamma+\eta+\delta)I\bigr)dt+\sigma_I\,dW_2.
$$

On a bounded Lipschitz domain $\Omega\subset\mathbb R^2$, the density $f(x,t)$ satisfies the
zero-flux Fokker–Planck equation

$$
\partial_tf+\nabla\!\cdot(F(x,u)f)
 =\frac12\sum_{j=1}^2\partial_{x_j}^2\bigl(\sigma_j^2(x,u)f\bigr),
\qquad f(\cdot,0)=f_0.
$$

Fix nonnegative control bounds $\bar u=(\bar u_1,\bar u_2,\bar u_3)$ and a common variation bound
$M$. An admissible control $u=(\alpha,\eta,v)$ satisfies
$u(t)\in R_U=[0,\bar u_1]\times[0,\bar u_2]\times[0,\bar u_3]$ for every $t\in[0,T]$, and each
component has total variation at most $M$ on $[0,T]$. The objective is

$$
J(f,u)=\int_0^T\ell(u(t))\,dt+
 \int_\Omega K(x)f(x,T)\,dx+
 \int_0^T\!\int_\Omega G(x,t)f(x,t)\,dx\,dt.
$$

Here a weak solution means the diagonal no-flux weak solution used by the declaration:
$f\in C([0,T];L^2(\Omega))\cap L^2((0,T)\times\Omega)$, with weak spatial derivatives
$\partial_jf\in L^2((0,T)\times\Omega)$, and, for every $t\in[0,T]$ and every smooth compactly
supported test function $\psi$ on $\mathbb R^2$ (not required to vanish on $\partial\Omega$),

$$
\int_\Omega f(t)\psi
=\int_\Omega f_0\psi-
 \int_0^t\!\int_\Omega\sum_{j=1}^2
 \left(\frac12\bigl(\sigma_j^2\partial_jf+(\partial_j\sigma_j^2)f\bigr)-F_jf\right)
 \partial_j\psi.
$$

This is the weak form of the zero-flux problem.

**Theorem.** Assume $T>0$; the squared noise intensities are jointly twice continuously
differentiable in state and control and are bounded below by a positive constant on
$\Omega\times R_U$; the control bounds $\bar u_i$ are nonnegative; $\ell$ is continuous and convex
on $R_U$; $K$ and $G$ are measurable and bounded; and $f_0\in L^2(\Omega)$. Then there are an
admissible control $u^*$ and a weak solution $f^*$ for $u^*$ such that

$$
J(f^*,u^*)\le J(g,u)
$$

for every admissible control $u$ and every weak solution $g$ for $u$.

## Remarks

The source's claims beyond the statement above. Theorem 3.1 assumes that “the control cost
$\ell:R_U\to[0,\infty)$ is continuous and convex, and that $\sigma_S^2,\sigma_I^2$ are twice
differentiable in $x$ and Lipschitz continuous in $u$ with a Lipschitz constant which is uniform
over $x\in\Omega$” (Theorem 3.1, first sentence). The declaration instead states the result under
joint $C^2$ regularity in $(x,u)$ and a positive uniform lower bound on the squared intensities.

Well-posedness and nonnegativity of the state are stated on the
[state-solution page](../../../../stochastic-epidemic-models/fokker-planck-control-of-a-stochastic-sir-model/exists-unique-state-solution.md).
The Pontryagin minimum principle is stated on the
[Hamiltonian page](../../../../stochastic-epidemic-models/fokker-planck-control-of-a-stochastic-sir-model/hamiltonian-le-of-optimal.md).

## Sources

- Christian Parkinson and Souvik Roy, "A Fokker-Planck Framework for Control of Epidemics",
  *Journal of Mathematical Biology* 93 (2026), 47, Section 3, Theorem 3.1,
  <https://doi.org/10.1007/s00285-026-02462-7>; preprint arXiv:2601.20181.
