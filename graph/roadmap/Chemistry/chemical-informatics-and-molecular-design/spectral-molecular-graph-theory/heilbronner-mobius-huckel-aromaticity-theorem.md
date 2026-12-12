# Heilbronner's Möbius–Hückel $4m$ aromaticity theorem

A Hückel ring of $N$ atoms has a closed $\pi$-shell for $4m+2$ electrons, a Möbius ring (one sign-inverted bond) for $4m$ electrons; for the neutral annulene ($N$ electrons, $N$ even) exactly one of the two is closed-shell.

Fix $N\ge3$, real $\alpha$ and $\beta<0$. The Hückel annulene has Hückel matrix $H=\alpha I+\beta A$ with $A_{r,r\pm1}=1$ (indices mod $N$) and all other entries $0$. The Möbius annulene has the same matrix except $A_{N,1}=A_{1,N}=-1$ (one bond with inverted overlap sign; any odd number of inverted bonds gives a matrix similar to it by a diagonal $\pm1$ matrix). Their orbital energies are

$$\varepsilon_k^{\mathrm H}=\alpha+2\beta\cos\frac{2\pi k}{N},\qquad\varepsilon_k^{\mathrm M}=\alpha+2\beta\cos\frac{(2k+1)\pi}{N},\qquad k=0,\dots,N-1.$$

Fill $q$ electrons ($0\le q\le2N$) into levels in increasing energy, two per orbital; the configuration is closed-shell if every energy level is either completely filled or empty. Then the Hückel ring is closed-shell iff $q\in\{0,2N\}$ or $q\equiv2\pmod4$, and the Möbius ring is closed-shell iff $q\in\{0,2N\}$ or $q\equiv0\pmod4$. The Hückel ring has a nonbonding level ($\varepsilon=\alpha$) iff $N\equiv0\pmod4$, and the Möbius ring iff $N\equiv2\pmod4$; such a level is doubly degenerate. Hence for even $N$ and $q=N$: if $N\equiv2\pmod4$ the Hückel ring is closed-shell and the Möbius ring has two electrons in a degenerate nonbonding pair, and if $N\equiv0\pmod4$ the roles are reversed. For odd $N$ and $q=N$ neither is closed-shell.

## Context

Graduate organic and quantum chemistry. Heilbronner's analysis of twisted annulenes is the origin of Möbius aromaticity and of the Hückel/Möbius selection rules for pericyclic transition states. The even Hückel ring case is the [Hückel cycle pairing](../../quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-cycle-pairing.md) situation.

## Depends on

- [Hückel matrix of a graph](../../quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-matrix.md)

## Proof depends on

- [Hückel matrix of a graph](../../quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-matrix.md)

## Expansion

The Hückel $A$ is a circulant with eigenvectors $(\omega^{kr})_r$, $\omega=e^{2\pi\mathrm i/N}$; the Möbius $A$ has eigenvectors $(\zeta^{(2k+1)r})_r$ with $\zeta=e^{\pi\mathrm i/N}$, since the phase $\zeta^{(2k+1)N}=-1$ absorbs the inverted bond. Degeneracies: $\cos(2\pi k/N)$ takes each value for $k$ and $N-k$, simple only at $k=0$ and (even $N$) $k=N/2$; $\cos((2k+1)\pi/N)$ pairs $k$ with $N-1-k$, simple only at $2k+1=N$ (odd $N$). Listing levels by increasing energy (decreasing cosine since $\beta<0$), cumulative capacities are $2,6,10,\dots$ ending with $2N$ in the Hückel case and $4,8,\dots$ ending with $2N$ in the Möbius case, which gives the closed-shell criteria. A zero cosine needs $4k=N$ or $3N$ (Hückel) or $2(2k+1)=N$ or $3N$ (Möbius). Lean ingredients: circulant and skew-circulant diagonalization, the cosine level ordering, and the switching similarity for sign-inverted bonds.

## Sources

- E. Heilbronner, *Hückel molecular orbitals of Möbius-type conformations of annulenes*, Tetrahedron Letters 5(29) (1964) 1923–1928. <https://doi.org/10.1016/s0040-4039(01)89474-0>
- Ivan Gutman and Oskar E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986. <https://doi.org/10.1007/978-3-642-70982-1>
