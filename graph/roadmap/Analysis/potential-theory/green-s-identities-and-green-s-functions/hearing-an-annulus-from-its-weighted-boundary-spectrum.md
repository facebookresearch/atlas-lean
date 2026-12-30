# Hearing an annulus from its weighted boundary spectrum

Consider the round annulus $R_0<|z|<R_1$, $0<R_0<R_1$, with constant positive boundary densities $\rho_0,\rho_1$ relative to Euclidean arclength on its inner and outer circles. The weighted Steklov data are the eigenvalues, **with multiplicities but without Fourier labels**, for harmonic functions satisfying $\partial_\nu u=\sigma\rho_j u$ on circle $j$, where $\nu$ is the outward unit normal. From these data one can recover exactly

$$L=\log(R_1/R_0),\qquad \{m_0,m_1\}=\{R_0\rho_0,R_1\rho_1\}.$$

Here $m_j$ is mass per radian, not total mass. The spectrum determines the Dirichlet Green function of $-\Delta$ in normalized log-radius and angle coordinates, even when distinct angular branches share eigenvalues. It does not specify the absolute radii, nor which mass belongs to which circle.

The reconstruction uses only the unique **positive** eigenvalue $d$ of odd multiplicity and two coefficients of the spectral heat trace $Z(t)=\sum_\sigma e^{-t\sigma}$, including zero and counting every copy. Let

$$M=\lim_{t\downarrow0}t\,Z(t)/2,\qquad C=\lim_{t\downarrow0}\frac{Z(t)-2M/t}{t}.$$

Then $L$ is the unique positive solution of

$$\frac{C+d}{d}=\frac{L}{6}-4\sum_{n\ge1}\frac{nL}{e^{2nL}-1}.$$

The two masses are the roots of $u^2-Mu+M/(dL)=0$, including the case of a double root. Conversely identical $L$ and identical unordered masses give exactly the same full spectrum. In particular an unlabeled collision at the radial level does not invalidate the reconstruction.

For log-radii $x=\log(|z|/R_0)$ and $y=\log(|z'|/R_0)$, write $a=\min(x,y)$, $b=\max(x,y)$ and $\phi=\arg z-\arg z'$. Off its pole the recovered kernel, normalized for Euclidean area, is

$$G(z,z')=\frac{a(L-b)}{2\pi L}+\frac1\pi\sum_{n\ge1}\frac{\sinh(na)\sinh(n(L-b))}{n\sinh(nL)}\cos(n\phi).$$

The value when $x=y$, $\phi\not\equiv0\pmod{2\pi}$ is the ordinary convergent Fourier sum, not a claim of absolute convergence there.

## Depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](../../partial-differential-equations/elliptic-equations/elliptic-rigidity-extrema-and-inverse-problems/inverse-conductivity-problem/dirichlet-to-neumann-map.md): with unit conductivity the boundary operator maps a Dirichlet trace to the normal derivative of its harmonic extension. Here its eigenvalue equation uses the stated density on the boundary. Angular mass on component $j$ is $m_j\,d\theta$ because arclength there is $R_j\,d\theta$.
- [Dirichlet Green's function from a harmonic correction](dirichlet-green-function.md): the Dirichlet kernel is zero on both boundary circles, is harmonic off the pole, and equals the plane fundamental solution $-(2\pi)^{-1}\log|z-z'|$ minus a harmonic correction regular at the pole. It is this kernel, not a kernel for a weighted Robin problem, that will be recovered from the measured spectrum.

## Proof depends on

- [Green's first identity](first-green-identity.md)
- [Fourier series of a square-integrable function converge in L²](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)
- [Taylor's theorem with the Lagrange remainder](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [Derivative jump of the Green kernel at the diagonal](../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/two-solution-green-kernels-on-the-line/deriv-within-kernel-jump.md)
- [Free-space fundamental solution of the negative Laplacian](free-space-fundamental-solution.md)

## Expansion

A good expansion links pages for:

- Multiplicity of the radial mode among the angular spectral blocks.
- The first heat-trace coefficients and their use in recovering the modulus and boundary masses.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.1, (6.4.7)–(6.4.9), printed p. 227, and the opening annulus remark on printed p. 228, for the separated angular and radial harmonic modes. The main result is derived here.
