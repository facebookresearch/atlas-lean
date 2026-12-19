# Bethe–Sommerfeld Theorem on Finitely Many Spectral Gaps

In two or more dimensions, the spectrum of a Schrödinger operator with a smooth periodic potential contains an entire half-line, so only finitely many spectral gaps can open.

Let $d \ge 2$, let $\Gamma \subset \mathbb{R}^d$ be an arbitrary lattice (a discrete subgroup of rank $d$), and let $V \in C^{\infty}(\mathbb{R}^d)$ be real-valued and $\Gamma$-periodic, $V(x + \gamma) = V(x)$ for all $x \in \mathbb{R}^d$ and $\gamma \in \Gamma$. Let $H = -\Delta + V$ be the self-adjoint operator on $L^2(\mathbb{R}^d)$ with domain $H^2(\mathbb{R}^d)$. Then there exists $E_0 \in \mathbb{R}$ such that

$$
[E_0, \infty) \subseteq \sigma(H).
$$

Equivalently, since $\sigma(H)$ is the union of the closed band intervals $[\min E_n, \max E_n]$ and only finitely many of them meet any bounded interval, the complement $\mathbb{R} \setminus \sigma(H)$ has only finitely many bounded connected components (spectral gaps).

## Context

The Bethe–Sommerfeld property says that in real crystals the high-energy bands always overlap, so the band structure becomes metallic-like at high energy; spectral gaps in two and three dimensions are a low-energy phenomenon. This contrasts with one dimension, where generic periodic potentials open infinitely many gaps.

## Depends on

- [Bloch–Floquet Decomposition and Thomas Absolute Continuity of Periodic Schrödinger Spectra](periodic-schrodinger-absolute-continuity.md)

## Proof depends on

- [Bloch–Floquet Decomposition and Thomas Absolute Continuity of Periodic Schrödinger Spectra](periodic-schrodinger-absolute-continuity.md)

## Expansion

By the Bloch–Floquet decomposition, $\sigma(H)$ is the union of the ranges of the band functions, so it suffices to show that every sufficiently large $\lambda$ is an eigenvalue of some fiber operator $H(k)$. Parnovski's proof compares $H(k)$ with the free fibers $(-i\nabla + k)^2$, whose eigenvalues are $\lvert\xi + k\rvert^2$ for $\xi \in \Gamma^{\ast}$, and uses a gauge transform (a near-identity unitary removing non-resonant parts of $V$) together with a decomposition of frequency space into resonance zones attached to lattice subspaces. The key counting estimate shows that for large $\lambda$ the set of $k$ with an eigenvalue near $\lambda$ has density of states bounded below in a way that prevents gaps, using the geometry of numbers of lattice points near spheres in dimension $d \ge 2$. Prerequisites include Floquet theory, pseudo-differential gauge transforms with symbol estimates, lattice-point counting near spheres, and perturbative eigenvalue counting for self-adjoint operators.

## Sources

- [L. Parnovski, Bethe–Sommerfeld conjecture, Ann. Henri Poincaré 9 (2008) 457–508](https://doi.org/10.1007/s00023-008-0364-x)
