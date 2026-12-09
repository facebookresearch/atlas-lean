# The quantum linear systems problem is BQP-complete

Deciding a local measurement on the normalized solution of a sparse, polynomially conditioned linear system is BQP-complete.

Let $\kappa \ge 2$ and consider the quantum linear systems problem: given an $O(1)$-sparse $N \times N$ Hermitian matrix $A$ with condition number $\le \kappa$ and $|b\rangle = |0\rangle$, estimate $\langle x | M | x \rangle$ to constant additive error $1/3$ for a local measurement $M$, where $|x\rangle = A^{-1}|b\rangle / \|A^{-1}|b\rangle\|$.

(Harrow–Hassidim–Lloyd 2009, equations (6)–(8); arXiv:0811.3171v3, Section 3)

Deciding whether $\langle x | M | x \rangle \ge 2/3$ or $\le 1/3$ for $O(1)$-sparse well-conditioned ($\kappa = \mathrm{poly}(n)$) linear systems of dimension $2^n$ is $\mathrm{BQP}$-complete.

## Proof sketch

Harrow, Hassidim and Lloyd's clock construction encodes an arbitrary $T$-gate circuit in a linear system with $\kappa = O(T)$ whose solution carries the circuit's output with constant probability.

## Depends on

- [No relativizing quantum linear systems algorithm beats linear condition-number scaling](condition-number-lower-bound-for-quantum-linear-systems.md)

## Proof depends on

- [No relativizing quantum linear systems algorithm beats linear condition-number scaling](condition-number-lower-bound-for-quantum-linear-systems.md)

## Sources

- A. W. Harrow, A. Hassidim and S. Lloyd, *Quantum algorithm for linear systems of equations*, Phys. Rev. Lett. 103 (2009), 150502 (full version arXiv:0811.3171v3, Section 3). <https://doi.org/10.1103/PhysRevLett.103.150502>
