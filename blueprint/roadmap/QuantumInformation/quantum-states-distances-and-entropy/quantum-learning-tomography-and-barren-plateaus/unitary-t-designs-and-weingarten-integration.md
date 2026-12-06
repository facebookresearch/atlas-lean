# Unitary t-designs and the 2-design Weingarten integration formula

A distribution $\nu$ on $U(d)$ is a unitary $t$-design if its $t$-fold twirl equals the Haar twirl on $(\mathbb{C}^d)^{\otimes t}$. For $t = 2$ and $d \ge 2$, the Weingarten formula evaluates every quadratic $2$-design integral explicitly in terms of $I \otimes I$ and the swap operator $\mathbb{F}$.

Let $d \ge 2$ and $t \ge 1$ be integers, and let $\mu_H$ be the normalized Haar probability measure on $U(d)$. A probability measure (or finite weighted ensemble) $\nu$ on $U(d)$ is an *(exact) unitary $t$-design* if for every operator $X \in \mathcal{L}((\mathbb{C}^d)^{\otimes t})$,

$$
\mathbb{E}_{U \sim \nu}\bigl[U^{\otimes t} X (U^\dagger)^{\otimes t}\bigr] = \int_{U(d)} U^{\otimes t} X (U^\dagger)^{\otimes t}\, d\mu_H(U).
$$

(Collins–Śniady 2006; Dankert–Cleve–Emerson–Livine 2009)

**(1) First-moment Haar integral.** For every $A, B \in M_d(\mathbb{C})$ and every unitary $1$-design $\nu$,

$$
\mathbb{E}_{U \sim \nu}\bigl[U A U^\dagger\bigr] = \frac{\operatorname{Tr}(A)}{d}\, I_d, \qquad \mathbb{E}_{U \sim \nu}\bigl[\operatorname{Tr}(U A U^\dagger B)\bigr] = \frac{\operatorname{Tr}(A)\operatorname{Tr}(B)}{d}.
$$

**(2) Second-moment Weingarten formula.** For every unitary $2$-design $\nu$ on $U(d)$ ($d \ge 2$) and all matrices $A, B, C, D \in M_d(\mathbb{C})$, writing $\mathbb{F}(|i\rangle \otimes |j\rangle) = |j\rangle \otimes |i\rangle$ for the swap operator on $\mathbb{C}^d \otimes \mathbb{C}^d$,

$$
\mathbb{E}_{U \sim \nu}\bigl[U^{\otimes 2} X (U^\dagger)^{\otimes 2}\bigr] = \frac{\operatorname{Tr}(X) - \frac{1}{d}\operatorname{Tr}(\mathbb{F} X)}{d^2 - 1}\, I \otimes I + \frac{\operatorname{Tr}(\mathbb{F} X) - \frac{1}{d}\operatorname{Tr}(X)}{d^2 - 1}\, \mathbb{F},
$$

and in particular for any $A, B, C, D \in M_d(\mathbb{C})$,

$$
\mathbb{E}_{U \sim \nu}\bigl[\operatorname{Tr}(U A U^\dagger B)\operatorname{Tr}(U C U^\dagger D)\bigr] = \frac{\operatorname{Tr}(A)\operatorname{Tr}(B)\operatorname{Tr}(C)\operatorname{Tr}(D) + \operatorname{Tr}(AC)\operatorname{Tr}(BD)}{d^2 - 1} - \frac{\operatorname{Tr}(AC)\operatorname{Tr}(B)\operatorname{Tr}(D) + \operatorname{Tr}(A)\operatorname{Tr}(C)\operatorname{Tr}(BD)}{d(d^2 - 1)}.
$$

## Proof sketch

By Schur–Weyl duality, the commutant of $\{U^{\otimes t} : U \in U(d)\}$ on $(\mathbb{C}^d)^{\otimes t}$ is spanned by the permutation operators $\{\pi : \pi \in S_t\}$. For $t = 2$, the commutant is $\operatorname{span}\{I \otimes I, \mathbb{F}\}$ with Gram matrix $G = \begin{pmatrix} d^2 & d \\ d & d^2 \end{pmatrix}$ under the Hilbert–Schmidt inner product. Because $d \ge 2$, $\det G = d^2(d^2 - 1) > 0$, and the Weingarten matrix is $G^{-1} = \frac{1}{d(d^2-1)}\begin{pmatrix} d & -1 \\ -1 & d \end{pmatrix}$. Expanding the orthogonal projection of $X$ onto $\operatorname{span}\{I \otimes I, \mathbb{F}\}$ gives both formulas directly.

## Depends on

- [Haar-random states and t-copy indistinguishability](../../../TheoryOfComputation/pseudorandomness-and-one-way-functions/pseudorandom-quantum-states-and-unitaries/haar-random-states.md)
- [Density matrices, pure states and reduced states](../density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Proof depends on

- [Haar-random states and t-copy indistinguishability](../../../TheoryOfComputation/pseudorandomness-and-one-way-functions/pseudorandom-quantum-states-and-unitaries/haar-random-states.md)

## Sources

- B. Collins and P. Śniady, *Integration with respect to the Haar measure on unitary, orthogonal and symplectic group*, Commun. Math. Phys. 264 (2006), 773–795, Section 2, Corollary 2.4. <https://doi.org/10.1007/s00220-006-1554-3>
- C. Dankert, R. Cleve, J. Emerson and E. Livine, *Exact and approximate unitary 2-designs and their application to fidelity estimation*, Phys. Rev. A 80 (2009), 012304, Section II. <https://doi.org/10.1103/PhysRevA.80.012304>
