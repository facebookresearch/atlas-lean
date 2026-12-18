# Allen–Bolker–Lou–Nevai SIS reaction–diffusion R0 and asymptotic profiles

For the spatially heterogeneous SIS reaction–diffusion model, the basic reproduction number is given by a variational principle, decreases with infected mobility from $\max\beta/\gamma$ to $\int\beta/\int\gamma$, and sharply separates extinction from the existence of a unique endemic equilibrium.

Let $\Omega\subset\mathbb{R}^n$ be a bounded smooth domain with Neumann boundary conditions, let $\beta,\gamma$ be positive Hölder continuous functions on $\bar\Omega$, and consider $S_t=d_S\Delta S-\beta SI/(S+I)+\gamma I$, $I_t=d_I\Delta I+\beta SI/(S+I)-\gamma I$ with $d_S,d_I>0$ and total population $N=\int_\Omega(S+I)>0$. Let $H^-=\{x:\beta(x)<\gamma(x)\}$ be the low-risk set.

**Theorem (Allen, Bolker, Lou and Nevai, 2008).** Under the hypotheses above, the basic reproduction number

$$
R_0=\sup_{\varphi\in H^1(\Omega)\setminus\{0\}}\frac{\int_\Omega\beta\varphi^2}{\int_\Omega\bigl(d_I|\nabla\varphi|^2+\gamma\varphi^2\bigr)}
$$

is a nonincreasing function of $d_I$ with $R_0\to\max_{\bar\Omega}\beta/\gamma$ as $d_I\to 0$ and $R_0\to\int\beta/\int\gamma$ as $d_I\to\infty$; the disease-free equilibrium is globally attractive if $R_0<1$, and a unique endemic equilibrium exists if and only if $R_0>1$. The source also studies the asymptotic profiles of the endemic equilibrium as $d_S$ or $d_I$ tends to zero.

## Depends on

None.

## Proof depends on

- [Strong maximum principle for uniformly elliptic operators](../../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/strong-maximum-principle-for-elliptic-operators.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. SIS reaction-diffusion model and the variational characterization of $R_0$.
2. Monotonicity of $R_0$ in $d_I$ and its limits.
3. Threshold dynamics and existence and uniqueness of the endemic equilibrium.

## Sources

- [L. J. S. Allen, B. M. Bolker, Y. Lou and A. L. Nevai, *Asymptotic profiles of the steady states for an SIS epidemic reaction-diffusion model*, Discrete and Continuous Dynamical Systems A 21 (2008), 1-20](https://doi.org/10.3934/dcds.2008.21.1)
