# Linearization of the resonant return displacement in the moving frame

At a resonant point $a$ of a smooth planar period annulus, set $L=mT=nP(a)$, $w=f(a)$ and $\alpha_* = \alpha(P(a))$. Use local coordinates $x(u,v)=\Phi(u,\Psi(v,a))$, where $\Phi$ and $\Psi$ are the flows of $f$ and $Jf$, respectively. With $\Delta$ denoting the displacement after elapsed time $L$, its derivatives at $(u,v,\varepsilon)=(0,0,0)$ are

$$\partial_u\Delta=0,\qquad \partial_v\Delta=n\alpha_* w,\qquad \partial_\varepsilon\Delta=(N+n\alpha_* M)w+M Jw,$$

where $M=M(t_0,a)$ and $N=N(t_0,a)$. In particular $N$ alone is not generally the coefficient of the velocity in the full parameter derivative.

## Depends on

- [Return displacement over a common forcing and orbit period](resonant-fixed-time-displacement.md)
- [The two Melnikov integrals for a periodically forced resonant orbit](melnikov-components-at-a-forcing-phase.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [The Euclidean plane](../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)

## Proof depends on

- [Differentiability in the initial point](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/has-fderiv-at-solutions-initial.md): at zero perturbation the state derivative of the time-$L$ map is $\Pi(L,0)$. The velocity is carried to the velocity, giving zero displacement derivative in direction $w$. Differentiating return after the state-dependent orbit period shows that $(\Pi(P(a),0)-I)Jw$ is tangential, so the one-period transverse coefficient is one.
- [The derivative solves the variational equation](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/has-deriv-at-fderiv-solutions-apply.md): adjoin the forcing clock and the constant parameter as state variables, with $\dot\tau=1$ and $\dot\varepsilon=0$. Variation of the initial parameter with initial position and phase fixed gives the spatial equation $y'=Df(x_s)y+G_s$, $y(0)=0$.
- [Smooth dependence on initial data](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/cont-diff-on-solutions.md) and [The flow domain is open](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-and-flows/is-open-maximal-mflow-domain.md): near the resonant trajectory the time-$L$ displacement is smooth jointly in the initial position and the perturbation parameter.
- [Variation of constants for time-varying linear systems](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md): in the frame $(w,Jw)$ the one-period transport is a shear with off-diagonal entry $\alpha_*$, whose $n$th power has entry $n\alpha_*$. For parameter variation the initial value is fixed: solve the forced variational equation with zero initial data. Applying the inverse moving-frame matrix to $G_s$ gives components $w_s\cdot G_s/\|w_s\|^2-\alpha(s)B(s)$ and $B(s)$; multiplication by the final shear gives the stated formula.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=338), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140 (2012), §12.5, pp. 327–328, (12.67), (12.70)–(12.73); §12.4, pp. 324–325, (12.44)–(12.49) for the transport and the initial coordinate directions.
