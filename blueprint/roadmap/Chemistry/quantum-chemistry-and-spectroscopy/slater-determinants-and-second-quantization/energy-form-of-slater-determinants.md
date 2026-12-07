# Energy form of Slater determinants

Matrix elements of the electronic Hamiltonian between Slater determinants of an orthonormal family of smooth, rapidly decaying spin-orbitals are given by the Slater–Condon rules. The full statement for admissible orbitals and the energy form, given under Expansion, remains mandatory for this page: the operator statement below is its source-facing specialization and does not by itself complete the page.

Fix nuclei and let $\{\varphi_p\}_{p\in P}$ be a finite orthonormal family of spin-orbitals, with $g_{pqrs}$ the two-electron integrals. For given coefficients $h_{pq}$, the *Slater–Condon expression* for two Slater determinants $\Phi,\Psi$ of $N\ge1$ distinct members means: for $\Phi=\Psi$ with members $\varphi_1,\dots,\varphi_N$,

$$
\sum_{i=1}^{N}h_{ii}+\sum_{1\le i<j\le N}\bigl(g_{ijij}-g_{ijji}\bigr);
$$

for a single replacement of $\varphi_i$ by $\varphi_k$ in the same row, $h_{ik}+\sum_j(g_{ijkj}-g_{ijjk})$; for a double replacement of $\varphi_i,\varphi_j$ by $\varphi_k,\varphi_l$, $g_{ijkl}-g_{ijlk}$; and $0$ for determinants differing in three or more orbitals (same-row replacement convention).

Suppose the spin components of every $\varphi_p$ are Schwartz functions on $\mathbb R^3$, and put $h_{pq}=\langle\varphi_p,(-\frac12\nabla^2+v)\varphi_q\rangle$ with $v(r)=-\sum_AZ_A|r-R_A|^{-1}$. Then for Slater determinants $\Phi,\Psi$ of $N\ge1$ distinct members, $\hat H_{\mathrm{el}}\Psi$ is square integrable and $\langle\Phi,\hat H_{\mathrm{el}}\Psi\rangle$ equals the Slater–Condon expression.

## Context

Undergraduate/graduate. This is the bridge between the continuum energy form and the finite matrix problems of Hartree–Fock theory, configuration interaction and quantum algorithms. Those pages use the required form-domain statement under Expansion, not only the operator statement above.

## Depends on

- [Slater determinant](slater-determinant.md)
- [Clamped-nuclei electronic Hamiltonian](../molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)
- [Electronic energy form](../molecular-hamiltonian-and-born-oppenheimer/electronic-energy-form.md)

## Proof depends on

- [Slater–Condon rules for one-electron operators](slater-condon-rules-one-electron.md)
- [Slater–Condon rules for two-electron operators](slater-condon-rules-two-electron.md)

## Expansion

Proof of the operator statement: a determinant of finitely many Schwartz orbitals is a Schwartz function of all position variables for each spin assignment, so its Laplacian is square integrable. Each Coulomb product is square integrable: in a translated coordinate $r_i-R_A$, or in the relative coordinate $r_i-r_j$ of a pair, the inverse-square singularity is locally integrable in three dimensions and the rapid decay in all spectator coordinates controls the rest, while away from the singularity the reciprocal is bounded. Hence $\hat H_{\mathrm{el}}\Psi\in L^2$, and the pairing is the literal $L^2$ inner product. The rules are the antisymmetrizer computation of the linked one- and two-electron pages with $f=-\frac12\nabla^2+v$ and $g=|r_1-r_2|^{-1}$, common orthonormal orbitals, ordered rows and the direct-minus-exchange term; for $N=1$ the two-electron contribution is the empty sum.

### Required form-domain statement retained for expansion

This statement is part of this page and is required. A formalization that proves only the operator statement above, or any symmetric-operator or Schwartz-only version, does not complete this page and does not acquire credit for it; it may be linked as this page only once the following statement is proved. The Hartree–Fock energy, Hartree–Fock equations, Brillouin, no-unfilled-shells, singlet–triplet, configuration-interaction and second-quantized matrix-element pages use it for admissible orbitals that need not be smooth: a compactly supported $H^1$ orbital with a jump in its derivative is admissible with finite pair integrals, but its Laplacian need not be square integrable.

Fix nuclei and let $\{\varphi_p\}_{p\in P}$ be a finite orthonormal family of admissible spin-orbitals (elements of $\mathcal A_1(R)$) whose pair integrals $\iint|\varphi_p(x_1)|^2|\varphi_q(x_2)|^2|r_1-r_2|^{-1}dx_1dx_2$ are finite for all $p,q\in P$. Put $h_{pq}=h(\varphi_p,\varphi_q)$ (one-electron form) and $g_{pqrs}$ the two-electron integrals. Then:

1. every Slater determinant $\Phi$ of $N\ge1$ distinct members lies in $\mathcal A_N(R)$;
2. for determinants $\Phi,\Psi$ of members, $\mathcal E_R(\Phi,\Psi)$ equals the sum of the one-electron Slater–Condon expression with $h_{pq}$ and the two-electron Slater–Condon expression with $g_{pqrs}$. In particular

    $$
    E_R(\Phi)=\sum_{i=1}^{N}h_{ii}+\sum_{1\le i<j\le N}\bigl(g_{ijij}-g_{ijji}\bigr),
    $$

    the single-replacement element is $h_{ik}+\sum_j(g_{ijkj}-g_{ijjk})$, the double-replacement element is $g_{ijkl}-g_{ijlk}$, and determinants differing in three or more orbitals give $0$ (same-row replacement convention).

Schwartz orbitals satisfy these hypotheses, and for them $\mathcal E_R(\Phi,\Psi)=\langle\Phi,\hat H_{\mathrm{el}}\Psi\rangle$ by integration by parts, so the operator statement is the instance of this statement in which the energy form is the operator pairing; the operator statement does not imply this one.

Proof. (1) Each term $\prod_j\varphi_{\sigma(j)}(x_j)$ of the determinant has real and imaginary parts of its spin components in $H^1(\mathbb R^{3N})$ with $\nabla_{r_i}$ acting on the $i$-th factor only (weak derivative of a product of functions of separate variables, by Fubini); antisymmetry holds by the determinant page. Coulomb integrability: $|\Phi|^2\le\sum_\sigma\prod_j|\varphi_{\sigma(j)}(x_j)|^2$ by Cauchy–Schwarz over the $N!$ terms, and integrating against $|r_i-R_A|^{-1}$ or $|r_i-r_j|^{-1}$ gives finite sums of one-orbital attraction integrals or pair integrals times norms. (2) The kinetic-plus-attraction part of $\mathcal E_R$ is a sum over electrons of one-body forms, symmetric under permutations; the antisymmetrizer computation of the one-electron rules applies verbatim with $h_{pq}$ the one-electron form, and the repulsion part is the two-electron rule. Missing prerequisite on the graph: the weak-derivative rule for products of Sobolev functions of separate variables (tensor products in $H^1$). The relation to the operator statement is integration by parts in $\mathcal E_R$ when the ket is Schwartz.

Provenance. The operator statement is the Slater–Condon rules for determinants of orthonormal spin-orbitals as stated by Simons and Nichols (rules i–iv, with the sign factor for reordering) and by the lecture notes, with a precise domain on which their operator integrals are literal; the Schwartz class is a sufficient specialization chosen here, not a hypothesis of those sources. The form-domain statement rests on the energy space of Lewin, Lieb and Seiringer (their Eq. (3)) and on their use of determinants of $H^1$ orbitals with kinetic energy the sum of the orbital kinetic energies (their Eqs. (19)–(20)); the general off-diagonal form statement is not printed there and is this page's combination of those statements with the operator rules, by the argument above.

## Sources

- Krzysztof Szalewicz et al., *Advanced Molecular Science: Electronic Structure Theory*, lecture notes, University of Delaware (dated December 17, 2017), §IV.B, Eqs. (22)–(31) (pp. 21–22). [physics.udel.edu/~szalewic/teach/838-17/lectures.pdf](https://www.physics.udel.edu/~szalewic/teach/838-17/lectures.pdf)
- Mathieu Lewin, Elliott H. Lieb and Robert Seiringer, *Universal Functionals in Density Functional Theory*, chapter in *Density Functional Theory — Modeling, Mathematical Analysis, Computational Methods, and Applications*; numbers from arXiv:1912.10424v4, §2.1, Eq. (3) and the display after it (energy space), and §2.4, Eqs. (19)–(20) (determinants of $H^1$ orbitals and their kinetic energy). <https://arxiv.org/abs/1912.10424v4>
- Jack Simons and Jeff Nichols, *Quantum Mechanics in Chemistry* (Oxford University Press, 1997), open edition on LibreTexts, §11.3 'The Slater–Condon Rules', rules i–v. [LibreTexts §11.3](https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/Quantum_Mechanics__in_Chemistry_(Simons_and_Nichols)/11%3A_Evaluating_the_Matrix_Elements_of_N-electron_Wavefunctions/11.03%3A_The_Slater-Condon_Rules)
