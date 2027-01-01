# Periodic potentials from a double eigenspace density

Fix a cell length $L>0$, an energy $E$ and an end sign $\sigma\in\{1,-1\}$. An unknown smooth real $L$-periodic potential $q$ gives the operator $-d^2/dx^2+q$ in $L^2(0,L;dx)$, with $H^2$ domain satisfying $u(L)=\sigma u(0)$, $u'(L)=\sigma u'(0)$. Suppose $E$ has multiplicity two. The measured function is $\rho(x)=P_E(x,x)$, where $P_E$ is the orthogonal projection onto that **whole eigenspace**, with kernel relative to ordinary $dx$. It is neither the density of a single normalized eigenfunction nor a resolvent diagonal. The cell need not be a least period.

**Range and all partners.** Require $\rho$ to be smooth, positive and $L$-periodic, with $\int_0^L\rho\,dx=2$. Write

$$r=\sqrt\rho,\qquad I=\int_0^L\rho(x)^{-1}\,dx,\qquad y(x)=I^{-1}\int_0^x\rho(s)^{-1}\,ds.$$

Test each integer $k\ge1$ with $(-1)^k=\sigma$. It is admissible exactly when

$$\int_0^L\rho(x)\exp(2\pi i k y(x))\,dx=0.$$

The record is realizable if and only if at least one index passes. For each passing index put $\kappa=\pi k$. There is exactly one corresponding potential, with the following projection kernel:

$$q_k(x)=E+\frac{r''(x)}{r(x)}-\frac{\kappa^2}{I^2\rho(x)^2},\qquad P_{E,k}(x,z)=r(x)r(z)\cos(\kappa[y(x)-y(z)]).$$

Exactly $k-1$ eigenvalues of the measured cell, counted with multiplicity, are below $E$. Thus an independently known cell ordering fixes $k$. Without that information different passing indices give different potentials, even with $E$ fixed.

**Band slopes.** Vary the boundary multiplier to $\sigma e^{i\eta}$ on both traces, keeping $q_k$ fixed. The two local eigenvalue branches through $E$ can be labeled with derivatives $+\kappa/I$ and $-\kappa/I$ at $\eta=0$. These are slopes with respect to *phase*, not phase divided by cell length, and the crossing branches are not kept in increasing energy order. For fixed $L,k$ all slope magnitudes in $(0,2\pi k/L^2]$ occur. Equality at the upper bound requires constant $\rho$ and hence constant $q_k$.

The admissible indices themselves can form **any** prescribed nonempty subset of the positive integers of the required parity. This is a statement about alternative potentials for the *same* density and energy, not the simultaneous gaps of a single potential. A proposed smooth positive mass-two density can also fail every index test.

## Depends on

- [Monodromy matrix, Floquet multipliers and Floquet exponents](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md), for the monodromy matrix of the cell and its multipliers.

## Proof depends on

- [Entire dependence of the principal matrix on the spectral parameter](../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/entire-principal-matrix.md), for unique solutions with prescribed Cauchy data and their entire dependence on the energy.
- [Floquet monodromy matrix and discriminant of a one-dimensional periodic Schrödinger equation](../../../Physics/quantum-mechanics/electronic-models-in-solids/bloch-and-floquet-band-theory/periodic-schrodinger-floquet-monodromy.md), for the determinant one of the monodromy matrix and its trace as the discriminant.
- [Variation of parameters for a second-order linear equation](../linear-systems-and-fundamental-matrices/duhamel-s-formula/particular-solution-by-variation-of-parameters.md), for the inverse of the shifted cell operator.
- [Spectral theorem for compact self-adjoint operators (range decomposition form)](../../operator-theory/spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md), for an orthonormal eigenbasis of the cell operator.
- [Fourier series of a square-integrable function converge in L²](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md), for the twisted exponential basis and Parseval's identity.

## Expansion

A good expansion links:

- the cell operator with the boundary multiplier $\sigma e^{i\eta}$ on both traces, on its $H^2$ domain, and its symmetry;
- the orthogonal projection onto an eigenspace and its continuous kernel relative to $dx$;
- an orthonormal eigenbasis of that cell operator, with real eigenvalues;
- the count of eigenvalues below $E$ as the largest dimension of a subspace of the domain on which the shifted form is negative definite;
- the substitution $f=r\,(g\circ y)$ that turns the shifted cell form into $I^{-1}\int_0^1(|g'|^2-\kappa^2|g|^2)\,dy$;
- the eigenvalue condition $\sigma\operatorname{tr}M(\lambda)=2\cos\eta$ for the multiplier $\sigma e^{i\eta}$, and the first-order expansion of the monodromy matrix in the energy;
- the Fourier series of the Poisson kernel.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=229), AMS Graduate Studies in Mathematics 157 (2014), §9.1, (9.1)–(9.6), printed pp. 217–218, for the differential expression, Lagrange identity and modified Wronskian; §9.2, (9.26), printed p. 224, for an example of coupled phase conditions.

The main result is derived here.
