# Goldstone Linked-Diagram Theorem

In Rayleigh-Schrodinger perturbation theory about a nondegenerate determinant ground state, the unlinked diagrams cancel order by order, so each energy coefficient is a sum of linked Goldstone diagrams only.

Let the one-particle space have finite dimension $M$ with orthonormal spin orbitals $\phi_p$, occupied indices $i,j,\dots \in \{1,\dots,N\}$ and virtual indices $a,b,\dots \in \{N+1,\dots,M\}$, and $1 \le N < M$. Let $H_0 = \sum_p \varepsilon_p a_p^\dagger a_p$ with real $\varepsilon_p$ satisfying $\varepsilon_i < \varepsilon_a$ for every occupied $i$ and virtual $a$, so that $\Phi_0 = a_1^\dagger \cdots a_N^\dagger |\mathrm{vac}\rangle$ is the nondegenerate lowest eigenvector of $H_0$ on the $N$-electron space with eigenvalue $E_0 = \sum_i \varepsilon_i$. Let $V$ be a Hermitian particle-number-conserving operator with at most two-body terms. Let $Q = 1 - |\Phi_0\rangle\langle\Phi_0|$ and $R_0 = Q (E_0 - H_0)^{-1} Q$ on the $N$-electron space; it is well defined because every determinant other than $\Phi_0$ has $H_0$-eigenvalue strictly above $E_0$. For $\lambda$ in a neighborhood of $0$, let $E(\lambda)$ be the analytic eigenvalue branch of $H_0 + \lambda V$ with $E(0) = E_0$, and write $E(\lambda) = E_0 + \sum_{n \ge 1} \lambda^n E^{(n)}$.

**Theorem.** For every $n \ge 1$,

$$
E^{(n)} = \Big\langle \Phi_0 \Big| V \big( R_0 V \big)^{n-1} \Big| \Phi_0 \Big\rangle_{\mathrm{L}},
$$

where the subscript $\mathrm{L}$ means: expand the matrix element by Wick's theorem relative to $\Phi_0$ into Goldstone diagrams, with each $R_0$ contributing the denominator $\big(\sum \varepsilon_{\text{holes}} - \sum \varepsilon_{\text{particles}}\big)^{-1}$ of the intermediate state, and keep exactly the linked diagrams, namely those that are connected and contain no disconnected closed part. All renormalization terms of the Rayleigh-Schrodinger series, those containing lower-order energies $E^{(k)}$ as factors, cancel exactly against the unlinked diagrams. In particular, if the orbitals and $V$ split into two mutually noninteracting fragments $A$ and $B$ with $\Phi_0 = \Phi_A \wedge \Phi_B$, then $E^{(n)} = E_A^{(n)} + E_B^{(n)}$ for every $n$.

## Context

The theorem is the reason many-body perturbation theory, and the coupled-cluster methods built on it, are size extensive: each energy coefficient scales linearly with the number of noninteracting copies. It is the foundational combinatorial identity of diagrammatic quantum chemistry.

## Depends on

None.

## Proof depends on

None.

## Expansion

One writes the Rayleigh-Schrodinger coefficients by the Bloch-Brillouin recursion with renormalization terms, expands every product by Wick's theorem into time-ordered Goldstone diagrams, and factors each unlinked diagram into its linked pieces. The key lemma is the factorization identity for energy denominators: the sum over all relative time orderings of two independent diagram pieces, each with its own denominators, equals the product of the separately summed pieces, which matches exactly the renormalization terms. An induction on the order then shows that all unlinked contributions cancel. A fully rigorous proof needs Wick's theorem in fermionic Fock space, a precise combinatorial definition of Goldstone diagrams and linkedness, the denominator-factorization identity, analyticity of the nondegenerate eigenvalue branch, and the recursion for its Taylor coefficients.

## Sources

- [J. Goldstone, Derivation of the Brueckner many-body theory, Proc. R. Soc. Lond. A 239 (1957) 267-279](https://doi.org/10.1098/rspa.1957.0037)
- [I. Shavitt and R. J. Bartlett, Many-Body Methods in Chemistry and Physics, Cambridge Univ. Press (2009), Ch. 6](https://doi.org/10.1017/CBO9780511596834)
