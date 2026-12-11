# The homoclinic Melnikov integral is the first variation of signed splitting

In the periodically perturbed planar homoclinic setting, fix a regular point $a$ on the unperturbed orbit and use the phase convention $g(s-t_0,\Phi(s,a),0)$. With unstable minus stable as the signed normal displacement, its derivative in perturbation size is

$$\partial_\varepsilon\Delta_a(t_0,0)=M_a(t_0).$$

This is the coefficient of first order at $\varepsilon=0$, not an identity between the integral and the full displacement at nonzero $\varepsilon$.

## Depends on

- [Signed displacement of the unstable and stable branches on a normal line](signed-displacement-of-the-two-branches.md)
- [Homoclinic Melnikov integral with a phase shift](homoclinic-melnikov-integral.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Planar determinant for Hippocrates' lunes](../../../../Geometry/euclidean-geometry/circles-and-conics/lune-of-hippocrates/det2.md)
- [Divergence of a vector field](../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)
- [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)

## Proof depends on

- [Bounded first-order variation on the stable and unstable tails](bounded-first-variations-on-the-homoclinic-tails.md): write $v^{\pm}$ for the two branch variations. The stable variation is controlled at positive time and the unstable one at negative time; do not impose zero initial data on either.
- [Planar determinant for Hippocrates' lunes](../../../../Geometry/euclidean-geometry/circles-and-conics/lune-of-hippocrates/det2.md): pair each variation with the velocity: $y^{\pm}=\det(f(\gamma),v^{\pm})$. The variational equation gives $(y^{\pm})^{\prime}= (\operatorname{div}f)(\gamma)y^{\pm}+\det(f(\gamma),g)$ via the trace identity of Problem 13.1.
- [Variation of constants for time-varying linear systems](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md): apply scalar variation of constants on finite subintervals. Multiplying by the negative integrated-divergence weight and subtracting the stable contribution from the unstable contribution at time zero combines the two one-sided integrals.

## Expansion

Attach the determinant–trace computation in Problem 13.1 and the hyperbolic tail estimates that make the weighted endpoint terms vanish when passing from finite intervals to (13.20).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=346), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §13.3, pp. 336–337, (13.14)–(13.17) and (13.20)–(13.22); the determinant calculation is assigned in Problem 13.1, p. 337.
