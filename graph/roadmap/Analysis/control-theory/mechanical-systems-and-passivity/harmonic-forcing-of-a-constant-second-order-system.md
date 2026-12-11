# Harmonic forcing of a constant second-order system

For a fixed real $n\times n$ matrix $A$, a constant column $F\in\mathbb R^n$ and a driving angular frequency $\omega>0$, the harmonically forced system for the displacement $x(t)\in\mathbb R^n$ is

$$x''(t)=A x(t)+F\cos(\omega t).$$

Here the second derivative is taken in each coordinate. In the mass–spring notation $M x''=Kx+G\cos(\omega t)$, $M$ is the diagonal matrix of positive masses, $Kx$ is the restoring force, and $G$ is the applied force amplitude. The mass-normalized coefficients are $A=M^{-1}K$ and $F=M^{-1}G$; $F$ measures force per unit mass.

## Depends on

- [Matrix Operator](../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/matrix-operator.md): a real matrix acts on the displacement or force column.
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md): the mass matrix is invertible.
- [Stiffness matrix of a finite spring network](../../../Physics/classical-mechanics/particles-and-oscillations/harmonic-oscillators-equilibrium-and-spring-netw/stiffness-matrix.md): the linked stiffness matrix has the opposite sign to Lebl’s $K$, since here $Kx$ is the restoring force on the right.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §3.6.1, pp. 152–153 (mass matrix and sign of the restoring force), and §3.6.3, equation (3.4), p. 159, with the force-per-unit-mass convention on pp. 159–160.
