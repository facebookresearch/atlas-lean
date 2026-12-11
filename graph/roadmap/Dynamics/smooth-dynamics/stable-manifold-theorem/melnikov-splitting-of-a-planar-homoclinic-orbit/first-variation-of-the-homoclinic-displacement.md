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
- [Planar determinant for Hippocrates' lunes](../../../../Geometry/euclidean-geometry/circles-and-conics/lune-of-hippocrates/det2.md): use the determinant convention $y^\pm=\det(f(\gamma),v^\pm)$. Teschl states the resulting scalar differential equation in (13.17), p. 336. The underlying general matrix identity is posed as an exercise in Problem 13.1, p. 337; it is not a conclusion of the linked determinant definition.
- [Variation of constants for time-varying linear systems](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md): apply the scalar identity first on a finite interval. At observation time zero the boundary term at $T$ is $\exp(-\int_0^T\operatorname{div} f(\gamma(r))\,dr)y^\pm(T)$; it is this weighted term that must vanish to pass to the stable or unstable infinite tail.

## Expansion

Attach a justification of weighted boundary-term decay at both saddle tails before taking the limit in (13.20). Lemma 13.3 gives boundedness of the appropriate branch variations, not by itself an estimate on their product with the integrating factor.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=347), AMS GSM 140, §13.3, pp. 336–337: the displacement derivative and scalar variational equation are (13.14)–(13.17), and the tail integral and first variation are stated in (13.20)–(13.22). The general determinant–trace calculation is posed as an exercise in Problem 13.1, p. 337. For scalar variation of constants see §3.4, Theorem 3.12, (3.97), p. 84.
