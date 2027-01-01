# Penetration depth and relaxation rate in a gel layer

For the swollen gel layer below, the penetration depth of each intermediate concentration lies between positive multiples of the square root of time at short times. The diffusivity at the final concentration determines the exponential rate of relaxation.

Use the coupled gel model with no body force or solvent injection. Let $z\in[0,L]$ be depth in the dry reference layer of thickness $L>0$, and let $t$ denote time. The deformation sends material coordinates $(X_1,X_2,z)$ to $(aX_1,bX_2,y(z,t))$ with fixed $a,b>0$ and $y_z>0$. The nominal solvent concentration $C$ and osmotic pressure depend only on $z,t$. Fix positive solvent molecular volume $v$, molecular diffusivity $D$, Boltzmann constant $k$ and absolute temperature $T$.

Fix concentrations $0<C_0<C_1$. For $q\in[C_0,C_1]$ set

$$
\lambda(q)=\frac{1+vq}{ab},\qquad
F(q)=\operatorname{diag}(a,b,\lambda(q)),\qquad
g(q)=W(F(q),q),\qquad A(q)=\frac{Dq\,g''(q)}{kT\lambda(q)^2}.
$$

Assume the free energy per dry volume $W$ is of class $C^3$ near this path of deformation gradients and concentrations, and $0<m\le A(q)\le M$ throughout the interval for constants $m,M$.

For $t>0$ prescribe nominal normal stress $s_{33}(L,t)=\sigma$ with $\sigma\in\mathbb R$, nominal solvent flux $J_3(L,t)=0$ and bath chemical potential $\mu(0,t)=g'(C_1)-v\sigma/(ab)$. At fixed stress, the linearized solvent balance and chemical boundary conditions at the uniform state $C_1$ for a smooth concentration perturbation $u(z,t)$ are

$$
u_t=A(C_1)u_{zz},\qquad u(0,t)=0,\qquad u_z(L,t)=0.
$$

For the **nonlinear** problem, suppose a classical solution exists for all $t>0$ with $C_0\le C\le C_1$. Assume $C,C_z,C_{zz},C_t$ are continuous up to both faces for positive times, and $C$ extends continuously to $t=0$ with value $C_0$ for $0<z\le L$. No continuity at $(0,0)$ is required.

For each $C_0<q<C_1$, let $r_q$ be the unique positive number satisfying

$$
\operatorname{erfc}(r_q)=\frac{\int_{C_0}^q A(s)\,ds}{\int_{C_0}^{C_1} A(s)\,ds},\qquad
\operatorname{erfc}(r)=1-\frac{2}{\sqrt\pi}\int_0^r e^{-s^2}\,ds.
$$

The deepest point $d_q(t)=\max\{z\in[0,L]:C(z,t)\ge q\}$ exists for every $t>0$ and satisfies

$$
\sqrt m\,r_q\le \liminf_{t\downarrow0}\frac{d_q(t)}{2\sqrt t}
\le \limsup_{t\downarrow0}\frac{d_q(t)}{2\sqrt t}\le \sqrt M\,r_q.
$$

The maximum relative deficit $R(t)=\max_{0\le z\le L}(C_1-C(z,t))/(C_1-C_0)$ is positive for every $t>0$ and has the exact exponential decay rate

$$
\lim_{t\to\infty}\frac{-\log R(t)}{t}=\frac{\pi^2 A(C_1)}{4L^2}.
$$

## Depends on

- [Coupled solvent diffusion and large deformation of a gel](coupled-diffusion-and-large-deformation-of-a-gel.md)
- [Complementary error function](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc.md)

## Proof depends on

- [Fick's second law from the continuity equation](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/fick-continuity-imply-diffusion.md)
- [Derivative of the complementary error function](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/has-deriv-at-erfc.md)
- [The complementary error function is strictly decreasing](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-strict-anti.md)
- [The complementary error function at zero](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-zero.md)
- [The complementary error function vanishes at infinity](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-tendsto-at-top.md)
- [The complementary error function is nonnegative on the nonnegative half-line](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-nonneg.md)
- [Constant-surface-concentration diffusion profile](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-profile.md)
- [Second derivative of the complementary error function](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-deriv2.md)
- [Second spatial derivative of the diffusion profile](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-profile-xxderiv-value.md)
- [The error-function profile solves the diffusion equation](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-profile-pde.md)
- [The complementary-error-function profile holds the surface concentration](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-profile-surface.md)
- [The half-line profile starts from an empty medium](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-profile-initial.md)

## Expansion

The remaining prerequisites are the scalar solvent balance at fixed nominal stress and a comparison principle for uniformly parabolic equations on an interval with upper limits at the initial corners.

## Sources

- [Coupled solvent diffusion and large deformation of a gel](coupled-diffusion-and-large-deformation-of-a-gel.md) for the model equations and conventions of Hong, Zhao, Zhou and Suo (not read; unverified). The linearization, penetration bounds and relaxation rate are derived here.
