# Austin-Heine-Sham Pseudopotential Non-Uniqueness Theorem

Adding $\sum_c|c\rangle\langle F_c|$ to a Hamiltonian, with $|c\rangle$ core eigenstates and $F_c$ arbitrary, gives a pseudo-Hamiltonian whose eigenvalues with non-core eigenvectors are exactly valence eigenvalues; the Phillips-Kleinman form is one choice of $F_c$.

Let $H$ be self-adjoint on a complex Hilbert space $\mathcal{H}$, let $|c\rangle\in D(H)$, $c=1,\dots,n$, be orthonormal with $H|c\rangle=E_c|c\rangle$, and let $P=\sum_c|c\rangle\langle c|$. For arbitrary vectors $F_1,\dots,F_n\in\mathcal{H}$ define the (generally non-self-adjoint) pseudo-Hamiltonian

$$
\tilde H=H+\sum_{c=1}^{n}|c\rangle\langle F_c|\qquad\text{on }D(H),
$$

and the $n\times n$ matrix $M_{cc'}=E_c\delta_{cc'}+\langle F_c|c'\rangle$.

(i) If $\tilde H\phi=E\phi$ with $\phi\in D(H)$ and $(1-P)\phi\ne0$, then $H\psi=E\psi$ for $\psi=(1-P)\phi$, and $P\psi=0$.

(ii) If $H\psi=E\psi$ with $\psi\in D(H)$, $\psi\ne0$ and $P\psi=0$, and if $E$ is not an eigenvalue of $M$, then there is a unique $a\in\mathbb{C}^n$ such that $\phi=\psi+\sum_ca_c|c\rangle$ satisfies $\tilde H\phi=E\phi$; it is given by

$$
\sum_{c'}\bigl(E\,\delta_{cc'}-M_{cc'}\bigr)a_{c'}=\langle F_c|\psi\rangle\qquad(c=1,\dots,n).
$$

(iii) For $F_c=(E-E_c)|c\rangle$, $\tilde H$ is the Phillips-Kleinman operator; then $\langle F_c|\psi\rangle=0$ and $E\delta_{cc'}-M_{cc'}=0$, so every $a\in\mathbb{C}^n$ in (ii) works.

Thus the valence eigenvalues are unchanged for every choice of the $F_c$, and the freedom in $F_c$ may be used to make pseudo-wavefunctions smooth.

## Context

This theorem shows that pseudopotentials are highly non-unique, and that this freedom can be spent on smoothness or locality without changing valence energies. It is the conceptual foundation of modern pseudopotential construction.

## Depends on

- [Phillips-Kleinman Cancellation Theorem](phillips-kleinman-cancellation.md)

## Proof depends on

None.

## Expansion

Because $H$ commutes with $P$ and the added operator has range in $P\mathcal{H}$, one has $(1-P)\tilde H=(1-P)H=H(1-P)$ on $D(H)$, so applying $1-P$ to $\tilde H\phi=E\phi$ gives (i). For (ii), substituting $\phi=\psi+\sum_ca_c|c\rangle$ gives $\tilde H\phi=E\psi+\sum_c\bigl(E_ca_c+\langle F_c|\psi\rangle+\sum_{c'}\langle F_c|c'\rangle a_{c'}\bigr)|c\rangle$, and comparing core components yields the linear system, uniquely solvable when $E\notin\operatorname{spec}(M)$. Part (iii) is a direct substitution using $P\psi=0$. Prerequisites are commutation of a self-adjoint operator with the projector onto finitely many of its eigenvectors and finite-dimensional linear algebra; the energy dependence of the Phillips-Kleinman choice must be tracked explicitly.

## Sources

- B. J. Austin, V. Heine and L. J. Sham, General theory of pseudopotentials, Phys. Rev. 127 (1962) 276-282. [doi:10.1103/PhysRev.127.276](https://doi.org/10.1103/PhysRev.127.276)
