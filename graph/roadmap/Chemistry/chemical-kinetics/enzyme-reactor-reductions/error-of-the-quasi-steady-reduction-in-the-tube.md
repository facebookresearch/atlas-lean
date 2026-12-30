# Error of the quasi-steady reduction in the tube

In the [tube without diffusion](enzyme-transport-in-a-tube-without-diffusion.md) let $s,c,p$ solve the transport equations with the stated data, differentiable in $0<y<t$ and continuous along each characteristic back to its starting point. For $F>0$ let $\sigma_F$ be the solution of $\sigma'=-\mu\sigma/(K_s+\sigma)$ on $[0,\infty)$ with $\sigma_F(0)=F$, and let $\sigma_0=0$. The formal [outer profiles](outer-quasi-steady-transport-law.md) at a point with $0<y<t$ are

$$
s^\circ(y,t)=\sigma_{f(t-y)}(y),\qquad c^\circ=\frac{s^\circ}{K_s+s^\circ}.
$$

For every $\varepsilon=E_0/S_0>0$ and every point with $0<y<t$, with $F=f(t-y)$,

$$
|s-s^\circ|\le\frac{4F}{K_s}\,\varepsilon,\qquad |p-(F-s^\circ)|\le\frac{3F}{K_s}\,\varepsilon,\qquad
|c-c^\circ|\le\frac{F}{K_s+F}\,e^{-K_sy/\varepsilon}+\frac{5F}{K_s^2}\,\varepsilon .
$$

With the [inlet profile](complex-profile-in-the-inlet-layer.md) $C(Y)=\frac F{K_s+F}\bigl(1-e^{-(K_s+F)Y}\bigr)$ the composite approximation of the complex satisfies

$$
\Bigl|c-\Bigl(c^\circ+C\bigl(\tfrac y\varepsilon\bigr)-\frac F{K_s+F}\Bigr)\Bigr|\le\Bigl(\frac1{K_s+F}+\frac{5F}{K_s^2}\Bigr)\varepsilon .
$$

Consequences for the observation window:

- If $f\le f_{\max}$, the errors of the substrate and of the product are at most $4f_{\max}\varepsilon/K_s$ at every point with $0<y<t$: at every distance downstream, up to the front $y=t$ and up to the inlet, for all times. At a point the bound uses only the value of $f$ on the characteristic through it, so no regularity of $f$ enters. The bound is a statement about a solution with the regularity above; that such a solution exists for a given feed $f$ is not claimed here.
- The substrate has no inlet layer to this order. For the complex, the bound above for the outer profile alone is at most $\bigl(\frac F{K_s+F}+\frac{5F}{K_s^2}\bigr)\varepsilon$ if $y\ge\frac{\varepsilon}{K_s}\log\frac1\varepsilon$ and $\varepsilon<1$. This distance is sufficient for the bound to be of order $\varepsilon$, not necessary for the actual error to be: for $F=0$ the error is $0$ at every $y$. The composite approximation needs no distance from the inlet.
- Ahead of the front, for $0<t<y$, suppose in addition that $s,c,p$ are differentiable in $0<t<y$ and continuous along each characteristic there back to the initial line $t=0$. Then $s=c=p=0$ there. The free enzyme does not vanish: in units of $E_0$ it is $1-c=1$. On the front $y=t$ nothing is claimed.

## Depends on

- [Enzyme transport in a tube without diffusion](enzyme-transport-in-a-tube-without-diffusion.md)
- [Outer quasi-steady transport law for the substrate](outer-quasi-steady-transport-law.md)
- [Complex profile in the enzyme inlet layer](complex-profile-in-the-inlet-layer.md)

## Proof depends on

- [Tube kinetics along a characteristic as a batch reaction](tube-kinetics-along-a-characteristic.md)
- [Uniform-in-time error of the quasi-steady substrate law](../../../Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/uniform-in-time-error-of-the-quasi-steady-substrate-law.md)
- [For K > 0 a positive reduced solution passes through every s₀ > 0](../../../Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/exists-reduced-solution.md), for $\sigma_F$
- [Global positive trajectories of the Michaelis–Menten system](../../../Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/global-positive-trajectories-of-the-michaelis-me/README.md), for the case $F=0$
- [Gronwall inequality in integral form](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md), for the case $F=0$ and for the region ahead of the front

## Related results

- [Implicit substrate law behind the inlet front](implicit-substrate-law-behind-the-inlet-front.md): a formula for $s^\circ$
- [Substrate balance along tube characteristics](substrate-balance-along-tube-characteristics.md)

## Expansion

A source check compares the scaling with the cited article. A finite reactor with an outlet condition, axial diffusion or an enzyme feed that varies in time needs a model of its own.

## Sources

- A. C. Fowler, [*Convective Diffusion of an Enzyme Reaction*](https://people.maths.ox.ac.uk/fowler/papers/1977.1.pdf#page=4), *SIAM Journal on Applied Mathematics* 33 (1977), no. 2, 289–297, §3, pp. 292–293, (20)–(31), for the tube model and formal profiles only.
- L. A. Segel and M. Slemrod, [*The Quasi-Steady-State Assumption: A Case Study in Perturbation*](https://doi.org/10.1137/1031091), *SIAM Review* 31 (1989), no. 3, pp. 446–477 (not read; unverified), as background for error estimates without flow.

The estimates and their proofs are derived here.
