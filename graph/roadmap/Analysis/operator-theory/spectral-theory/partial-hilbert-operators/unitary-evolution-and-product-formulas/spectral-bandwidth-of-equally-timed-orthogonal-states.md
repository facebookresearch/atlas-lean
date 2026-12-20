# Spectral bandwidth of equally timed orthogonal states

Fix $N\ge2$, $T>0$, a self-adjoint operator $A$, possibly unbounded, on a complex Hilbert space, and a unit vector $v$; $e^{-iTA}$ is the unitary group of $A$ at time $T$. Suppose the scalar spectral law of $v$ is supported in $[a,a+W]$. No bound is required on $A$ away from the spectral space seen by $v$. The Gram matrix of $v,e^{-iTA}v,\ldots,e^{-i(N-1)TA}v$ is the identity only if

$$TW\ge B_N:=2\pi(N-1)/N.$$

Equality is attainable, and at equality the scalar law is **exactly uniform** on the $N$ energies $a+2\pi j/(NT)$, $0\le j<N$. This is a statement about a band's ordinary width, not the length of an unmarked arc after reducing energies modulo $2\pi/T$.

There is a quantitative version with two independent errors. In the scaled energy coordinate $x=T(\lambda-a)$ write $\mu$ for the state law, $s_j=2\pi j/N$ for the critical grid, and $\sigma=N^{-1}\sum_{j=0}^{N-1}\delta_{s_j}$. Suppose $\mu$ is supported in $[0,B_N+\varepsilon]$ with $0\le\varepsilon\le1$ and put

$$\eta=\max_{1\le k<N}|\langle v,e^{-ikTA}v\rangle|.$$

Here $W_2(\mu,\sigma)$ is the quadratic Wasserstein distance with the **ordinary line distance**: the square root of the infimum of $\int|x-y|^2\,d\pi(x,y)$ over probability measures $\pi$ on $\mathbb R^2$ with marginals $\mu$ and $\sigma$. Then $W_2(\mu,\sigma)\le C_N\sqrt{\varepsilon+\eta}$, where $C_N$ depends only on $N$. In energy rather than scaled-energy units divide this distance bound by $T$. The transport controls both distance to the grid and the amount of mass assigned to each grid point. For every fixed $N\ge3$ the exponent $1/2$ cannot be improved even if one error is identically zero: there are sharp examples both at the critical width and with an exactly orthogonal orbit.

## Depends on

- [The unitary exponential of a self-adjoint operator](unitary-exponential-and-its-domain.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [The Fejér kernel](../../../../harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-kernel.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Expansion

A good expansion links:

- the orbit overlaps $\langle v,e^{-ikTA}v\rangle$ as Fourier moments of the scalar spectral law of $v$, and the realization of any compactly supported law by a multiplication operator;
- a nonnegative trigonometric polynomial of degree $N-1$ on $[0,B_N]$ with zero mean, vanishing exactly at the grid $2\pi j/N$;
- discrete Fourier inversion on $N$ points and the averaging of trigonometric polynomials of degree below $N$ over the grid;
- the quadratic Wasserstein distance on the line, couplings, and the gluing of two couplings through a finitely supported middle law;
- the Fejér cardinal weights $|D_j|^2$ as a partition of unity with $D_j(s_l)=\delta_{jl}$;
- a real trigonometric polynomial of degree at most $N-1$ with $2N-1$ zeros in a period, counted with multiplicity, vanishes identically;
- the implicit function theorem for smooth maps.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=157), AMS Graduate Studies in Mathematics 157 (2014), §5.1, Theorem 5.1(i), printed pp. 145–146, for the strongly continuous unitary group; §3.1, Theorem 3.2, (3.29)–(3.30), printed p. 104, for the spectral integral and vector-state identities.
- The main result is derived here.
