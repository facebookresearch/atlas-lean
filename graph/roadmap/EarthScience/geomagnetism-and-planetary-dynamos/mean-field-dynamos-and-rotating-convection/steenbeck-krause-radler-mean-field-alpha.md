# Steenbeck–Krause–Rädler mean-field alpha-effect dynamo theorem

Helical turbulence produces a mean electromotive force parallel to the mean magnetic field, and this alpha-effect can make large-scale fields grow exponentially.

## Statement

Split the velocity and the magnetic field into ensemble means and fluctuations, $\mathbf{u}=\mathbf{u}'$ and $\mathbf{B}=\overline{\mathbf{B}}+\mathbf{b}'$, where the turbulence has zero mean flow. Assume that $\mathbf{u}'$ is statistically homogeneous, isotropic and stationary, but not mirror-symmetric. Assume further that the first-order smoothing approximation applies: in the equation for $\mathbf{b}'$, the term $\nabla\times(\mathbf{u}'\times\mathbf{b}'-\overline{\mathbf{u}'\times\mathbf{b}'})$ is negligible. Finally, assume that $\overline{\mathbf{B}}$ varies slowly compared with the correlation length and time of $\mathbf{u}'$, and take the perfectly conducting limit for the fluctuations. Then the mean electromotive force $\boldsymbol{\mathcal{E}}=\overline{\mathbf{u}'\times\mathbf{b}'}$ is:

$$
\boldsymbol{\mathcal{E}}=\alpha\overline{\mathbf{B}}-\beta\nabla\times\overline{\mathbf{B}},\qquad\alpha=-\frac13\int_0^\infty\overline{\mathbf{u}'(\mathbf{x},t)\cdot\boldsymbol{\omega}'(\mathbf{x},t-\tau)}\,d\tau,\qquad\beta=\frac13\int_0^\infty\overline{\mathbf{u}'(\mathbf{x},t)\cdot\mathbf{u}'(\mathbf{x},t-\tau)}\,d\tau,
$$

where $\boldsymbol{\omega}'=\nabla\times\mathbf{u}'$. With constant $\alpha$ and $\eta_T=\eta+\beta$, the mean field then obeys:

$$
\partial_t\overline{\mathbf{B}}=\alpha\nabla\times\overline{\mathbf{B}}+\eta_T\nabla^2\overline{\mathbf{B}},\qquad\nabla\cdot\overline{\mathbf{B}}=0.
$$

The alpha-squared dynamo theorem follows. For each $\mathbf{k}\in\mathbb{R}^3\setminus\{\mathbf{0}\}$ with $k=|\mathbf{k}|$, the helical Fourier mode with $i\mathbf{k}\times\hat{\mathbf{B}}=\mathrm{sgn}(\alpha)\,k\hat{\mathbf{B}}$ is an exact solution with the growth rate below:

$$
\overline{\mathbf{B}}=\mathrm{Re}\big[\hat{\mathbf{B}}e^{i\mathbf{k}\cdot\mathbf{x}+pt}\big],\qquad{p}=|\alpha|k-\eta_Tk^2.
$$

So whenever $\alpha\ne0$, every scale with $0<k<|\alpha|/\eta_T$ grows exponentially.

## Remarks

The mean field can be axisymmetric even though the total field is not, so Cowling's theorem does not apply to the mean field. In spherical geometry, adding differential rotation gives alpha-omega dynamos.

## Depends on

- [Alfvén's frozen-in magnetic flux theorem](../kinematic-dynamo-and-antidynamo-theorems/alfven-frozen-in-magnetic-flux.md)
- [Cowling's axisymmetric anti-dynamo theorem](../kinematic-dynamo-and-antidynamo-theorems/cowling-axisymmetric-antidynamo-theorem.md)

## Proof depends on

None.

## Sources

- Steenbeck, M., Krause, F. and Rädler, K.-H. (1966). Berechnung der mittleren Lorentz-Feldstärke für ein elektrisch leitendes Medium in turbulenter, durch Coriolis-Kräfte beeinflußter Bewegung. *Zeitschrift für Naturforschung A* 21.
- Krause, F. and Rädler, K.-H. (1980). *Mean-Field Magnetohydrodynamics and Dynamo Theory*. Pergamon Press.
- Moffatt, H. K. (1978). *Magnetic Field Generation in Electrically Conducting Fluids*. Cambridge University Press.
