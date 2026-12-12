# QMA-Completeness of N-Representability

Deciding whether a given two-body reduced density matrix, up to inverse-polynomial accuracy, comes from some $N$-fermion state is QMA-complete, so no efficient general characterization of 2-RDM $N$-representability is expected.

Let $d\ge N\ge2$ and let $\wedge^N\mathbb{C}^d$ be the $N$-fermion space over $d$ modes. For a density operator $\sigma$ on $\wedge^N\mathbb{C}^d$ (positive semidefinite, trace one) define its two-body reduced density matrix $\rho_2(\sigma)$ on $\wedge^2\mathbb{C}^d$ by

$$
\langle kl|\rho_2(\sigma)|ij\rangle=\binom{N}{2}^{-1}\operatorname{Tr}\bigl(\sigma\,a_i^{\dagger}a_j^{\dagger}a_la_k\bigr),
$$

normalized to trace one. A trace-one positive semidefinite $\rho$ on $\wedge^2\mathbb{C}^d$ is (ensemble) $N$-representable if $\rho=\rho_2(\sigma)$ for some such $\sigma$; the set of $N$-representable matrices is compact and convex.

The promise problem $N$-REPRESENTABILITY takes as input $d$, $N\le d$ with $d$ polynomial in the input length, a trace-one positive semidefinite $\rho$ on $\wedge^2\mathbb{C}^d$ whose entries are given with polynomially many bits, and a threshold $\beta\ge1/q(d)$ for a fixed polynomial $q$. Under the promise that either $\rho$ is $N$-representable (YES) or $\|\rho-\rho'\|_1\ge\beta$ for every $N$-representable $\rho'$ (NO), decide which case holds.

Then $N$-REPRESENTABILITY is QMA-complete: it lies in QMA, and every problem in QMA reduces to it by a classical polynomial-time reduction (an oracle reduction, as in the source). Equivalently, an efficient algorithm deciding membership in the set of $N$-representable 2-RDMs to inverse-polynomial accuracy would place QMA inside the corresponding efficient class.

## Context

Variational 2-RDM methods would make electronic-structure calculations polynomial if $N$-representability had an efficient description; this theorem explains why only approximate necessary conditions are available. It recasts a long-standing quantum chemistry problem in quantum complexity theory.

## Depends on

None.

## Proof depends on

None.

## Expansion

Membership: Merlin sends polynomially many copies of a purported $N$-fermion state, and Arthur estimates enough two-body observables, after a Jordan-Wigner encoding into qubits, to test closeness of the reduced matrix to $\rho$ with inverse-polynomial resolution; a convex-duality argument chooses the test observables, using the separating-hyperplane characterization of the convex set of $N$-representable matrices. Hardness: the ground energy of a two-body fermionic Hamiltonian $K$ equals $\min\operatorname{Tr}(K\rho)$ over $N$-representable $\rho$, and the two-body fermionic Hamiltonian problem is shown to be QMA-hard by encoding qubit $2$-local Hamiltonians into fermion modes; an oracle for $N$-representability then finds this minimum by polynomial-time convex optimization (ellipsoid-type methods with a membership oracle). Prerequisites include definitions of QMA and promise problems, the Kitaev-type QMA-completeness of local Hamiltonians, the fermion encoding with energy-gap control, and the membership-to-optimization reduction for convex bodies with explicit error bounds.

## Sources

- Y.-K. Liu, M. Christandl and F. Verstraete, Quantum computational complexity of the N-representability problem: QMA complete, Phys. Rev. Lett. 98 (2007) 110503. [doi:10.1103/PhysRevLett.98.110503](https://doi.org/10.1103/PhysRevLett.98.110503)
