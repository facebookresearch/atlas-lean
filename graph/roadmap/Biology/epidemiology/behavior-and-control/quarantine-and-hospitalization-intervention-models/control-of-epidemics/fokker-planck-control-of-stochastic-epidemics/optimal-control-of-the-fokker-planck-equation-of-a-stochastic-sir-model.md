# Optimal control of the Fokker–Planck equation of a stochastic SIR model

**Model.** A controlled SIR model has birth rate $b$, death rate $\delta$, infection rate $\beta$
and recovery rate $\gamma$. Its three controls are a reduction $\alpha(t)$ of infectivity, an extra
removal rate $\eta(t)$ of infected individuals, and a vaccination rate $v(t)$ of susceptible
individuals. With $X=(S,I)$ and Itô noise,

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

Controls $u=(\alpha,\eta,v)$ take values in a compact box and each component has bounded total
variation on $[0,T]$. The objective is

$$
J(f,u)=\int_0^T\ell(u(t))\,dt+
 \int_\Omega K(x)f(x,T)\,dx+
 \int_0^T\!\int_\Omega G(x,t)f(x,t)\,dx\,dt.
$$

**Theorem.** Assume $T>0$; the squared noise intensities are jointly twice continuously
differentiable in state and control and are bounded below by a positive constant on
$\Omega$ and the control box; the control bounds are nonnegative; $\ell$ is continuous and convex
on the control box; $K$ and $G$ are measurable and bounded; and $f_0\in L^2(\Omega)$. Then there
are an admissible control $u^*$ and a weak solution $f^*$ of the Fokker–Planck equation such that

$$
J(f^*,u^*)\le J(g,u)
$$

for every admissible control $u$ and every corresponding weak solution $g$.

## Remarks

Well-posedness and nonnegativity of the state are stated on the
[state-solution page](../../../../stochastic-epidemic-models/fokker-planck-control-of-a-stochastic-sir-model/exists-unique-state-solution.md).
The Pontryagin minimum principle is stated on the
[Hamiltonian page](../../../../stochastic-epidemic-models/fokker-planck-control-of-a-stochastic-sir-model/hamiltonian-le-of-optimal.md).

## Sources

- Christian Parkinson and Souvik Roy, "A Fokker-Planck Framework for Control of Epidemics",
  *Journal of Mathematical Biology* 93 (2026), 47, Section 3, Theorem 3.1,
  <https://doi.org/10.1007/s00285-026-02462-7>; preprint arXiv:2601.20181.
