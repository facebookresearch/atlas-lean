# Li–Peng–Wang varying total population enhances persistence in diffusive SIS

For a spatially heterogeneous SIS reaction–diffusion model with a linear source of susceptibles, so that the total population is not conserved, the reproduction number defined by a variational principle gives threshold dynamics: infection dies out when $R_0<1$ and an endemic equilibrium exists when $R_0>1$.

Let $\Omega\subset\mathbb{R}^n$ be a bounded smooth domain with Neumann boundary conditions, let $\Lambda,\beta,\gamma,\mu$ be positive Hölder continuous functions on $\bar\Omega$, and let $d_S,d_I>0$. Consider $S_t=d_S\Delta S+\Lambda-\mu S-\frac{\beta SI}{S+I}+\gamma I$ and $I_t=d_I\Delta I+\frac{\beta SI}{S+I}-(\gamma+\mu)I$, with the convention $\frac{SI}{S+I}=0$ where $S+I=0$, and nonnegative continuous initial data. Define

**Theorem (Li, Peng and Wang, 2017).** Under the hypotheses above, with

$$
R_0=\sup_{\varphi\in H^1(\Omega)\setminus\{0\}}\frac{\int_\Omega\beta\varphi^2}{\int_\Omega\bigl(d_I|\nabla\varphi|^2+(\gamma+\mu)\varphi^2\bigr)},
$$

if $R_0<1$ then for every solution $I(\cdot,t)\to 0$ uniformly and $S(\cdot,t)$ converges to the unique positive solution of $d_S\Delta S+\Lambda-\mu S=0$ with Neumann conditions; if $R_0>1$ the system has at least one endemic equilibrium with both components positive on $\bar\Omega$, and the infection is uniformly persistent for solutions with $I(\cdot,0)\not\equiv 0$: there is $\eta>0$ with $\liminf_{t\to\infty}\min_{\bar\Omega}I(\cdot,t)\ge\eta$ for all such solutions.

## Depends on

None.

## Proof depends on

- [Strong maximum principle for uniformly elliptic operators](../../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/strong-maximum-principle-for-elliptic-operators.md)
- [Eigenvalues lie within the Rayleigh quotient bounds](../../../../Analysis/inequalities/kantorovich-bhatia-davis-and-popoviciu-inequalit/eigenvalue-mem-icc-of-rayleigh-bounds.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Well-posedness, positivity and the disease-free equilibrium determined by the linear source.
2. Variational reproduction number and extinction for $R_0<1$ by comparison with the linearized infected equation.
3. Uniform persistence and existence of an endemic equilibrium for $R_0>1$.

## Sources

- [H. Li, R. Peng and F.-B. Wang, *Varying total population enhances disease persistence: Qualitative analysis on a diffusive SIS epidemic model*, Journal of Differential Equations 262 (2017), 885-913](https://doi.org/10.1016/j.jde.2016.09.044)
