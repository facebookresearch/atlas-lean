# Wilson GF-Matrix Secular Equation

The harmonic vibrational frequencies of a molecule written in internal coordinates are exactly the square roots of the eigenvalues of the product of Wilson's kinetic matrix G and the force-constant matrix F, and these eigenvalues are real and nonnegative.

Let a molecule have $N \ge 3$ nuclei with masses $m_1, \dots, m_N > 0$, let $M$ be the $3N \times 3N$ diagonal mass matrix, and let $x \in \mathbb{R}^{3N}$ be the Cartesian displacement from a nonlinear equilibrium configuration. Let $n = 3N - 6$ and let $B$ be a real $n \times 3N$ matrix of rank $n$ whose rows annihilate the six infinitesimal rigid translations and rotations of the equilibrium configuration, and set $s = Bx \in \mathbb{R}^n$ (linearized internal coordinates). Define

$$
G = B M^{-1} B^{\mathsf T} \in \mathbb{R}^{n \times n},
$$

which is symmetric positive definite. For displacement velocities $\dot x$ that are $M$-orthogonal to the rigid motions (the linearized Eckart conditions), the kinetic energy is $2T = \dot s^{\mathsf T} G^{-1} \dot s$. Let the harmonic potential be $2V = s^{\mathsf T} F s$ with $F$ a real symmetric $n \times n$ matrix.

Then the Euler-Lagrange equations are $\ddot s = -GF s$, and they admit a nonzero solution of the form $s(t) = A \cos(\omega t + \varphi)$ with $\omega \ge 0$ if and only if

$$
\det(GF - \lambda I_n) = 0, \qquad \lambda = \omega^2 .
$$

Moreover $GF$ is similar to the symmetric matrix $G^{1/2} F G^{1/2}$, so $GF$ is diagonalizable with $n$ real eigenvalues counted with multiplicity, and its eigenvectors can be chosen $G^{-1}$-orthonormal. If $F$ is positive semidefinite, every eigenvalue satisfies $\lambda \ge 0$; if $F$ is positive definite, every eigenvalue satisfies $\lambda > 0$. Expressed in wavenumbers $\tilde\nu$ (with $c$ the speed of light), $\lambda = 4\pi^2 c^2 \tilde\nu^2$.

## Context

The GF method reduces normal-coordinate analysis of polyatomic molecules to a finite-dimensional eigenvalue problem in chemically meaningful internal coordinates. It underlies force-field refinement, isotope-shift analysis, and the interpretation of infrared and Raman spectra.

## Depends on

None.

## Proof depends on

None.

## Expansion

Let $R$ be the six-dimensional span of infinitesimal rigid motions; since $BR = 0$ and $\operatorname{rank} B = n$, the restriction of $B$ to the $M$-orthogonal complement $R^{\perp_M}$ is a linear bijection onto $\mathbb{R}^n$, and its inverse is $s \mapsto M^{-1} B^{\mathsf T} G^{-1} s$, because $M^{-1}B^{\mathsf T} y$ is $M$-orthogonal to every $r \in R$. Substituting into $2T = \dot x^{\mathsf T} M \dot x$ gives $2T = \dot s^{\mathsf T} G^{-1} \dot s$, and Lagrange's equations give $G^{-1}\ddot s + F s = 0$. The similarity $G^{-1/2}(GF)G^{1/2} = G^{1/2} F G^{1/2}$ reduces the spectral claims to the spectral theorem for real symmetric matrices and Sylvester's law of inertia. Needed foundations: the rigid-motion subspace and its dimension six for nonlinear configurations, the positive-definite square root, and the equivalence of oscillatory solutions with eigenvectors of $GF$.

## Sources

- E. B. Wilson Jr., A Method of Obtaining the Expanded Secular Equation for the Vibration Frequencies of a Molecule, J. Chem. Phys. 7, 1047-1052 (1939), [doi:10.1063/1.1750363](https://doi.org/10.1063/1.1750363)
- E. B. Wilson Jr., Some Mathematical Methods for the Study of Molecular Vibrations, J. Chem. Phys. 9, 76-84 (1941), [doi:10.1063/1.1750829](https://doi.org/10.1063/1.1750829)
