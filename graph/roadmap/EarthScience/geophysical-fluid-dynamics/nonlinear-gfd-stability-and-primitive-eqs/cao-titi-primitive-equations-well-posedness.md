# Cao–Titi global well-posedness theorem for the primitive equations

The three-dimensional viscous primitive equations of large-scale ocean and atmosphere dynamics have a unique global strong solution for arbitrarily large initial data in $H^1$.

## Statement

Let $M\subset\mathbb{R}^2$ be a bounded domain with smooth boundary, $h>0$, and $\Omega=M\times(-h,0)$ with coordinates $(x,y,z)$; write $\Gamma_u=M\times\{0\}$, $\Gamma_b=M\times\{-h\}$ and $\Gamma_s=\partial M\times[-h,0]$, and let $\mathbf{n}$ be the outward unit horizontal normal on $\Gamma_s$. Let $\nabla=(\partial_x,\partial_y)$ and $\Delta=\partial_x^2+\partial_y^2$ be the horizontal gradient and Laplacian. Fix positive constants $\nu_h,\nu_v,\kappa_h,\kappa_v,\alpha$, real constants $f_0,\beta$ with Coriolis parameter $f=f_0+\beta y$, and a heat source $Q\in H^1(\Omega)$; let $\mathbf{k}$ be the upward unit vector, so $\mathbf{k}\times\mathbf{v}=(-v_2,v_1)$. The unknowns are the horizontal velocity $\mathbf{v}=(v_1,v_2)$, the vertical velocity $w$, the pressure $p$ and the temperature $T$, governed (in the nondimensional form used by Cao and Titi, with the hydrostatic balance written as $\partial_zp+T=0$) by

$$
\begin{aligned}
&\partial_t\mathbf{v}+(\mathbf{v}\cdot\nabla)\mathbf{v}+w\,\partial_z\mathbf{v}+\nabla p+f\,\mathbf{k}\times\mathbf{v}-\nu_h\Delta\mathbf{v}-\nu_v\partial_z^2\mathbf{v}=\mathbf{0},\\
&\partial_zp+T=0,\\
&\nabla\cdot\mathbf{v}+\partial_zw=0,\\
&\partial_tT+\mathbf{v}\cdot\nabla T+w\,\partial_zT-\kappa_h\Delta T-\kappa_v\partial_z^2T=Q,
\end{aligned}
$$

in $\Omega\times(0,\infty)$, with boundary conditions $\partial_z\mathbf{v}=\mathbf{0}$, $w=0$, $\partial_zT+\alpha T=0$ on $\Gamma_u$; $\partial_z\mathbf{v}=\mathbf{0}$, $w=0$, $\partial_zT=0$ on $\Gamma_b$; and $\mathbf{v}\cdot\mathbf{n}=0$, $\partial_{\mathbf{n}}\mathbf{v}\times\mathbf{n}=0$, $\partial_{\mathbf{n}}T=0$ on $\Gamma_s$; and initial conditions $\mathbf{v}(\cdot,0)=\mathbf{v}_0$, $T(\cdot,0)=T_0$. The vertical velocity is determined by $w(x,y,z,t)=-\int_{-h}^{z}\nabla\cdot\mathbf{v}(x,y,\xi,t)\,d\xi$, and the condition $w=0$ on $\Gamma_u$ becomes the constraint $\nabla\cdot\int_{-h}^{0}\mathbf{v}\,dz=0$ in $M$.

Let $\mathbf{v}_0\in H^1(\Omega;\mathbb{R}^2)$ satisfy $\nabla\cdot\int_{-h}^{0}\mathbf{v}_0\,dz=0$ in $M$ and $\mathbf{v}_0\cdot\mathbf{n}=0$ on $\Gamma_s$, and let $T_0\in H^1(\Omega)$. Then for every $\mathcal{T}>0$ there exists a unique strong solution on $[0,\mathcal{T}]$, namely a pair $(\mathbf{v},T)$ with

$$
\mathbf{v}\in C([0,\mathcal{T}];H^1(\Omega)^2)\cap L^2(0,\mathcal{T};H^2(\Omega)^2),\qquad T\in C([0,\mathcal{T}];H^1(\Omega))\cap L^2(0,\mathcal{T};H^2(\Omega)),
$$

and $\partial_t\mathbf{v}\in L^2(0,\mathcal{T};L^2(\Omega)^2)$, $\partial_tT\in L^2(0,\mathcal{T};L^2(\Omega))$, which together with the $w$ determined above and a pressure $p$ (unique up to an additive function of $t$) satisfies the system almost everywhere and the boundary and initial conditions in the trace sense. The solution depends continuously on the initial data.

## Expansion

- Reformulation: eliminate $w$ and $p$ through the continuity equation and the hydrostatic balance, writing $p=p_s(x,y,t)-\int_{-h}^{z}T\,d\xi$, and split $\mathbf{v}=\bar{\mathbf{v}}+\tilde{\mathbf{v}}$ into its barotropic vertical mean $\bar{\mathbf{v}}=\frac{1}{h}\int_{-h}^{0}\mathbf{v}\,dz$ and baroclinic remainder $\tilde{\mathbf{v}}$, deriving a forced two-dimensional Navier–Stokes-type system for $\bar{\mathbf{v}}$ and a three-dimensional equation for $\tilde{\mathbf{v}}$.
- Basic $L^2$ energy estimate and global weak solutions, following Lions, Temam and Wang.
- Local existence and uniqueness of strong solutions for $H^1$ initial data.
- Uniform-in-time bounds on $T$ in $L^\infty(0,\mathcal{T};L^p(\Omega))$ for large finite $p$ from the temperature equation.
- The $L^\infty(0,\mathcal{T};L^6(\Omega))$ estimate of the baroclinic part $\tilde{\mathbf{v}}$.
- The $L^\infty(0,\mathcal{T};H^1(M))$ estimate of the barotropic part $\bar{\mathbf{v}}$, using the two-dimensional Ladyzhenskaya inequality and the $L^6$ bound on $\tilde{\mathbf{v}}$.
- The $L^\infty(0,\mathcal{T};L^2(\Omega))$ estimate of $\partial_z\mathbf{v}$, then the full $H^1$ estimate of $\mathbf{v}$ and of $T$ by Gronwall's inequality.
- Continuation of the local strong solution to $[0,\mathcal{T}]$ for every $\mathcal{T}>0$ using the a priori $H^1$ bound.
- Uniqueness and continuous dependence from an $L^2$ energy estimate for the difference of two strong solutions.

## Depends on

- [Thermal wind from hydrostatic and geostrophic balance](../thermal-wind-balance/thermal-wind-of-hydrostatic.md)

## Proof depends on

None.

## Sources

- C. Cao and E. S. Titi, *Global well-posedness of the three-dimensional viscous primitive equations of large scale ocean and atmosphere dynamics*, Annals of Mathematics 166 (2007).
- J.-L. Lions, R. Temam and S. Wang, *New formulations of the primitive equations of atmosphere and applications*, Nonlinearity 5 (1992).
- J.-L. Lions, R. Temam and S. Wang, *On the equations of the large-scale ocean*, Nonlinearity 5 (1992).
- G. M. Kobelkov, *Existence of a solution in the large for the 3D large-scale ocean dynamics equations*, Comptes Rendus Mathématique, Académie des Sciences, Paris 343 (2006).
- I. Kukavica and M. Ziane, *On the regularity of the primitive equations of the ocean*, Nonlinearity 20 (2007).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics: Fundamentals and Large-Scale Circulation*, 2nd ed., Cambridge University Press (2017).
