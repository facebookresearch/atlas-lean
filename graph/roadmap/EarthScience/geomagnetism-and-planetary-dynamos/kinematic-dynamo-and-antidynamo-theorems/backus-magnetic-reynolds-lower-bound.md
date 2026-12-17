# Backus's magnetic Reynolds number lower-bound theorem

Backus (1958) and Proctor (1977), as presented in Moffatt and Dormy (2019, Ch. 6, §6.2, pp. 146-148), state that a flow in a conducting sphere can act as a dynamo only if both its speed-based and its strain-based magnetic Reynolds numbers exceed explicit thresholds.

The fluid fills the ball $V=\{|\mathbf{x}|<a\}$ and has constant diffusivity $\eta>0$. The velocity $\mathbf{u}$ is smooth, with $\nabla\cdot\mathbf{u}=0$, and $\mathbf{u}\cdot\mathbf{n}=0$ on $|\mathbf{x}|=a$. The magnetic field $\mathbf{B}$ satisfies $\partial_t\mathbf{B}=\nabla\times(\mathbf{u}\times\mathbf{B})+\eta\nabla^2\mathbf{B}$ and $\nabla\cdot\mathbf{B}=0$ in $V$. The exterior is insulating, with $\nabla\times\mathbf{B}=\mathbf{0}$ and $\nabla\cdot\mathbf{B}=0$ there, and $\mathbf{B}$ is continuous across $|\mathbf{x}|=a$ and of order $|\mathbf{x}|^{-3}$ at infinity. Define:

$$
U=\sup_{V\times[0,\infty)}|\mathbf{u}|,\qquad e=\sup_{V\times[0,\infty)}\lambda_{\max}(\mathsf{S}),\qquad\mathsf{S}_{ij}=\tfrac12(\partial_iu_j+\partial_ju_i),
$$

$$
R_m=\frac{aU}{\eta},\qquad R_{m,\mathrm{strain}}=\frac{a^2e}{\eta},\qquad E(t)=\frac12\int_{\mathbb{R}^3}|\mathbf{B}|^2\,d^3\mathbf{x}.
$$

Moffatt and Dormy (2019, Ch. 6, §6.2, pp. 146-148), crediting Backus (1958) and Proctor (1977), state that every solution satisfies the strain bound on the right below, and, if $R_m\le\pi$, also the speed bound on the left:

$$
E(t)\le{E(0)}\exp\!\Big(-\frac{2\pi\eta}{a^2}(\pi-R_m)\,t\Big),\qquad{E(t)}\le{E(0)}\exp\!\Big(-\frac{2\eta}{a^2}(\pi^2-R_{m,\mathrm{strain}})\,t\Big).
$$

They conclude that a necessary condition for dynamo action, meaning a solution whose energy does not decay to zero, is:

$$
R_m\ge\pi\qquad\text{and}\qquad{R_{m,\mathrm{strain}}}\ge\pi^2.
$$

## Depends on

None.

## Proof depends on

None.

## Expansion

Both bounds rest on the free-decay Poincaré inequality below. A complete expansion adds a planned page stating it, with a source that settles it, and lists that page under `## Proof depends on` here. The inequality states that every field $\mathbf{B}$ admissible above, meaning smooth and divergence-free in $V$, curl-free and divergence-free in $|\mathbf{x}|>a$, continuous across $|\mathbf{x}|=a$ and of order $|\mathbf{x}|^{-3}$ at infinity, satisfies:

$$
\int_V|\nabla\times\mathbf{B}|^2\,d^3\mathbf{x}\ge\frac{\pi^2}{a^2}\int_{\mathbb{R}^3}|\mathbf{B}|^2\,d^3\mathbf{x}.
$$

## Sources

- Backus, G. (1958). A class of self-sustaining dissipative spherical dynamos. *Annals of Physics* 4(4), pp. 372-447, [DOI:10.1016/0003-4916(58)90054-x](https://doi.org/10.1016/0003-4916(58)90054-x), credited for the bounds as presented in Moffatt and Dormy (2019), Ch. 6, §6.2, pp. 146-148 (not read; unverified).
- Proctor, M. R. E. (1977). On Backus' necessary condition for dynamo action in a conducting sphere. *Geophysical and Astrophysical Fluid Dynamics* 9(1), pp. 89-93, [DOI:10.1080/03091927708242317](https://doi.org/10.1080/03091927708242317), credited for the bounds as presented in Moffatt and Dormy (2019), Ch. 6, §6.2, pp. 146-148 (not read; unverified).
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*, 1st edition. Cambridge University Press, Ch. 6, §6.2 "Rate-of-strain criterion", pp. 146-148, [DOI:10.1017/9781107588691](https://doi.org/10.1017/9781107588691) (not read; unverified).
