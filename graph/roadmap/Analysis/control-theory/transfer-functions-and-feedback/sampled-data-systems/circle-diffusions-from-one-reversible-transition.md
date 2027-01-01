# Circle diffusions from one reversible transition

On the labeled circle $\mathbb R/(2\pi\mathbb Z)$, observe at one known time $T>0$ a smooth strictly positive transition density $p(x,y)$ relative to $dm(y)=dy/(2\pi)$. Its rows have integral one. Assume that **this step** is reversible: $\rho(x)p(x,y)=\rho(y)p(y,x)$ for a positive probability density $\rho$ relative to $m$. No reversibility of a sought continuous-time generator is assumed. Determine all smooth real periodic $D>0,b$ such that the time-$T$ backward transition operator of $D(x)\partial_x^2+b(x)\partial_x$ is the observed one. The circle, time units and drift orientation are fixed.

First recover $\rho$: for any base point $x_0$, normalize $p(x_0,x)/p(x,x_0)$ to have integral one. Checking the balance identity for every pair tests the hypothesis; a failure is **outside** this theorem, not a general diffusion nonexistence test. Use the stationary mass coordinate $y=F(x)=\int_0^x\rho(u)\,du$ modulo $2\pi$, and denote by $K$ the conjugated observation operator on $L^2(m)$ in the $y$ coordinate. It is a compact self-adjoint contraction fixing constants. Put $e_n(y)=e^{iny}$.

**Translation-invariant step in the mass coordinate.** Test whether each $e_n$ is an eigenvector, $K e_n=k_n e_n$. In this case there is an embedding exactly when there exist $a>0$, $\sigma\in\{-1,1\}$ with

$$k_n=\sigma^n e^{-aTn^2}\quad(n\in\mathbb Z).$$

In particular $0<|k_1|<1$, $a=-\log|k_1|/T$, and $\sigma=\operatorname{sign}k_1$. All generators in mass coordinates are $a\partial_y^2+c\partial_y$, with $cT\in2\pi\mathbb Z$ if $\sigma=1$ and $cT\in\pi+2\pi\mathbb Z$ if $\sigma=-1$. A half-turn step is reversible despite its negative odd multipliers. None of the half-turn step's embeddings is continuously reversible.

**All other steps.** There is at most one embedding. Reject a negative eigenvalue or a nontrivial kernel. Otherwise take $B=T^{-1}\log K$ by the spectral calculus (zero may be an accumulation point). Require every $e_n$ to belong to $D(B)$. Define $a(y)=-\operatorname{Re}(e_{-1}Be_1)(y)$ as an almost-everywhere class. Require a smooth periodic strictly positive representative and test

$$Be_n=(-n^2 a+in a')e_n\qquad(n\in\mathbb Z)$$

in $L^2(m)$. These tests are necessary and sufficient; the unique mass-coordinate generator is $f\mapsto(af')'$. In particular its current is zero. The derivative term in the test cannot be discarded merely because the first harmonic supplied the coefficient.

For either branch, writing a surviving mass-coordinate operator as $(a f')'+c f'$, convert back to the original coefficients by

$$D(x)=\frac{a(F(x))}{\rho(x)^2},\qquad b(x)=\frac{a'(F(x))+c-D(x)\rho'(x)}{\rho(x)}.$$

A second full transition at time $S>0$ with $S/T$ irrational distinguishes every remaining drift alias, even if the second step is not reversible.

## Depends on

- [Detailed balance](../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/detailed-balance.md): the balance equation, used here in its density version for a transition density on the circle.
- [Domain of the generator](../../../partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/strongly-continuous-semigroups-and-mild-solution/generator-domain.md): the backward generator of the sought diffusion semigroup.
- [Spectral theorem for compact self-adjoint operators](../../../operator-theory/spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/README.md): $K$ is a compact self-adjoint contraction, with its eigenvalues and eigenvectors.
- [Fourier series](../../../harmonic-analysis/fourier-series/README.md): the characters $e_n$ and Fourier coefficients on the circle.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the spectral logarithm $B=T^{-1}\log K$ and its domain $D(B)$.

## Expansion

A good expansion links:

- Existence, uniqueness, smoothness and positivity of the transition kernel of $\alpha\partial^2+\beta\partial$ on the circle, for smooth periodic $\alpha>0$ and $\beta$.
- Change of variables of a one-dimensional diffusion generator under a circle diffeomorphism.
- The fixed vectors of an integral operator with a strictly positive continuous Markov kernel on the circle are the constants.
- Non-extinction for this diffusion: a nonzero smooth datum never evolves to zero, by the energy quotient $\int a|u'|^2\,dm/\int|u|^2\,dm$.
- A strongly continuous semigroup of self-adjoint operators whose time-$T$ member $K$ is compact, positive and injective is $Q_t=e^{tT^{-1}\log K}$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4, (1.4.8), printed p. 18, for divergence-form diffusion; §4.5, (4.5.18)–(4.5.22), printed p. 162, for the Fourier series, coefficients and orthogonality; §6.1.3(c), printed p. 212, for periodic endpoint conditions.

The main result is derived here.
