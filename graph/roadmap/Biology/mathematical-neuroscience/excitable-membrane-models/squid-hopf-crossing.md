# Transverse crossing on the squid equilibrium curve

Consider the space-clamped Hodgkin–Huxley field with the squid parameters and constant current
$I$ in µA/cm². Write $I_\infty(V)$ for the steady-state current at depolarization $V$ in mV.
For each $0<I<I_\infty(6)$ there is exactly one equilibrium with $0<V<6$. It is

$$
x(I)=\bigl(V(I),m_\infty(V(I)),h_\infty(V(I)),n_\infty(V(I))\bigr),
\qquad I_\infty(V(I))=I.
$$

The map $x$ is smooth and $V'(I)=1/I_\infty'(V(I))>0$.

Let $V_H$ be the [unique zero of the third Hurwitz determinant on $[0,6]$](squid-hopf-bracket.md)
and $I_H=I_\infty(V_H)$. Let $A(I)$ be the Jacobian in the state variables at $x(I)$, and
$p_j(V)$ the coefficient of $z^{4-j}$ in the characteristic quartic at voltage $V$.
Then $A(I)$ is Hurwitz for $0<I<I_H$. At $I_H$ it has the simple pair of eigenvalues
$\pm i\omega$, where $\omega=\sqrt{p_3(V_H)/p_1(V_H)}$, and both remaining eigenvalues
have negative real part. On an open interval about $I_H$ there is a smooth complex eigenvalue
$\lambda(I)$ of $A(I)$ with

$$
\lambda(I_H)=i\omega,\qquad
\left.\frac{d}{dI}\operatorname{Re}\lambda(I)\right|_{I=I_H}>0.
$$

## Depends on

- [Hodgkin–Huxley vector field](../hodgkin-huxley-model/field.md)
- [Squid parameters with applied current](../hodgkin-huxley-equilibria-under-an-applied-curre/squid-i.md)
- [Point of the equilibrium branch](../hodgkin-huxley-equilibria-under-an-applied-curre/eq-point.md)
- [Steady-state current](../hodgkin-huxley-equilibria-under-an-applied-curre/iss.md)
- [Jacobian of the field](../hodgkin-huxley-model/jac.md)
- [Characteristic quartic](../hodgkin-huxley-equilibria-under-an-applied-curre/char-q.md)
- [Hurwitz matrices](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/nonsingular-m-matrices/is-hurwitz.md)
- [Spectral Hopf conditions](../hodgkin-huxley-equilibria-under-an-applied-curre/is-spectral-hopf-candidate.md)
- [Bracket for the first squid Hopf candidate](squid-hopf-bracket.md)

## Proof depends on

- [Characterization of all equilibria at a given current](../hodgkin-huxley-equilibria-under-an-applied-curre/field-squid-i-eq-zero-iff.md)
- [Zero steady-state current at rest](../hodgkin-huxley-model/steady-current-squid-zero.md)
- [Strict increase of the steady-state current](../hodgkin-huxley-model/strict-mono-on-steady-current-squid.md)
- [Positive slope of the steady-state current](../hodgkin-huxley-model/steady-current-deriv-squid-pos.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [Arrowhead eigenvalues are roots of the characteristic quartic](../hodgkin-huxley-equilibria-under-an-applied-curre/mem-spectrum-iff.md)
- [Hurwitz criterion for the arrowhead matrix](../hodgkin-huxley-equilibria-under-an-applied-curre/is-hurwitz-of-hdet-pos.md)
- [Spectral Hopf conditions at a zero of the determinant](../hodgkin-huxley-equilibria-under-an-applied-curre/is-spectral-hopf-candidate-of-hdet-eq-ze.md)

## Expansion

Separate the smooth inverse of the current–voltage relation from the simple-root derivative
of the characteristic quartic and the sign of the crossing with respect to current.

## Sources

- ATLAS, `Domains.Biology.Biophysics.HodgkinHuxleyCurrent`, definitions `squidI`, `eqPoint`,
  `Iss`, `arrowAt` and `Arrow.IsSpectralHopfCandidate`, for the branch and spectral conventions.
  The current parametrization on this interval and the transverse crossing are derived here.
