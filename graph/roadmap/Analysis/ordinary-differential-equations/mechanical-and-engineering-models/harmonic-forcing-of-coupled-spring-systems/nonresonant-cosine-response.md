# Nonresonant cosine response of a second-order system

Consider $x''=Ax+F\cos(\omega t)$ with $A$ a constant real square matrix, $F$ a real column and $\omega>0$. Suppose $-\omega^2$ is not an eigenvalue of $A$. Then $A+\omega^2 I$ is invertible, and one particular solution is

$$x_p(t)=c\cos(\omega t),\qquad c=(A+\omega^2 I)^{-1}(-F),$$

where $I$ is the identity matrix of the same size as $A$.

## Depends on

- [Harmonic forcing of a constant second-order system](harmonic-forcing-of-a-constant-second-order-system.md)
- [Eigenvalues of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md): eigenvalues are taken for the action of $A$ on the real columns.
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

- [For m, k > 0, A cos(ωt) solves the oscillator with energy k A² / 2](../../../../Physics/classical-mechanics/particles-and-oscillations/harmonic-oscillators-equilibrium-and-spring-netw/oscillator-explicit-solution.md): the second derivative of each trial coordinate is $-\omega^2$ times that coordinate.
- [Eigenvalues are the roots of the characteristic polynomial](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/has-eigenvalue-iff-is-root-charpoly.md): the shift is nonsingular away from an eigenvalue.
- [Solution of a square system with invertible matrix](../../../../LinearAlgebra/matrix-decompositions/unique-solutions-of-square-linear-systems/mul-vec-eq-iff-inv-mul-vec.md): substitution gives the amplitude equation $(A+\omega^2 I)c=-F$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §3.6.3, p. 159, equation (3.4) and the calculation of the coefficient vector before Example 3.6.3, carried out there for the undamped mass–spring matrices $A=M^{-1}K$ of §3.6.1, pp. 152–153 (only real negative or zero eigenvalues); §3.9.3, pp. 185–186, gives the calculation for an arbitrary real square matrix $A$.
