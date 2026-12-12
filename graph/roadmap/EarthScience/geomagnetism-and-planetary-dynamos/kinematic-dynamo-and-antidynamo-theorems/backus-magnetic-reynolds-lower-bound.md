# Backus's magnetic Reynolds number lower-bound theorem

A flow in a conducting sphere can act as a dynamo only if both its speed-based and its strain-based magnetic Reynolds numbers exceed explicit thresholds.

## Statement

Use the setting of Cowling's theorem without any symmetry assumption. The fluid fills the ball $V=\{|\mathbf{x}|<a\}$ and has constant diffusivity $\eta>0$. The velocity $\mathbf{u}$ is smooth, with $\nabla\cdot\mathbf{u}=0$, and $\mathbf{u}\cdot\mathbf{n}=0$ on $|\mathbf{x}|=a$. The exterior is insulating, and $\mathbf{B}$ is continuous across $|\mathbf{x}|=a$ and of order $|\mathbf{x}|^{-3}$ at infinity. Define:

$$
U=\sup_{V\times[0,\infty)}|\mathbf{u}|,\qquad e=\sup_{V\times[0,\infty)}\lambda_{\max}(\mathsf{S}),\qquad\mathsf{S}_{ij}=\tfrac12(\partial_iu_j+\partial_ju_i),
$$

$$
R_m=\frac{aU}{\eta},\qquad R_{m,\mathrm{strain}}=\frac{a^2e}{\eta},\qquad E(t)=\frac12\int_{\mathbb{R}^3}|\mathbf{B}|^2\,d^3\mathbf{x}.
$$

The constant $\pi^2\eta/a^2$ is the smallest free-decay rate of a magnetic field in the ball. It rests on the variational inequality below, valid for every admissible field:

$$
\int_V|\nabla\times\mathbf{B}|^2\,d^3\mathbf{x}\ge\frac{\pi^2}{a^2}\int_{\mathbb{R}^3}|\mathbf{B}|^2\,d^3\mathbf{x}.
$$

Then every solution satisfies the strain bound on the right below, and, if $R_m\le\pi$, also the speed bound on the left:

$$
E(t)\le{E(0)}\exp\!\Big(-\frac{2\pi\eta}{a^2}(\pi-R_m)\,t\Big),\qquad{E(t)}\le{E(0)}\exp\!\Big(-\frac{2\eta}{a^2}(\pi^2-R_{m,\mathrm{strain}})\,t\Big).
$$

Hence a necessary condition for dynamo action, meaning a solution whose energy does not decay to zero, is:

$$
R_m\ge\pi\qquad\text{and}\qquad{R_{m,\mathrm{strain}}}\ge\pi^2.
$$

## Remarks

The energy identity can be written in two ways. One form is $\dot{E}=\int_V\mathbf{B}\cdot\mathsf{S}\mathbf{B}-\eta\int_V|\nabla\times\mathbf{B}|^2$. The other is $\dot{E}=\int_V\mathbf{u}\cdot((\nabla\times\mathbf{B})\times\mathbf{B})-\eta\int_V|\nabla\times\mathbf{B}|^2$. Each bound follows by combining one form with the variational inequality. The velocity-based form is commonly credited to Childress; the strain-based form is Backus's, and Proctor examines its hypotheses.

## Depends on

- [Alfvén's frozen-in magnetic flux theorem](alfven-frozen-in-magnetic-flux.md)
- [Cowling's axisymmetric anti-dynamo theorem](cowling-axisymmetric-antidynamo-theorem.md)

## Proof depends on

None.

## Sources

- Backus, G. (1958). A class of self-sustaining dissipative spherical dynamos. *Annals of Physics* 4.
- Childress, S. (1969). Théorie magnétohydrodynamique de l'effet dynamo. *Cours du Département de Mécanique de la Faculté des Sciences de Paris*.
- Proctor, M. R. E. (1977). On Backus' necessary condition for dynamo action in a conducting sphere. *Geophysical and Astrophysical Fluid Dynamics*.
- Moffatt, H. K. (1978). *Magnetic Field Generation in Electrically Conducting Fluids*. Cambridge University Press.
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*. Cambridge University Press.
