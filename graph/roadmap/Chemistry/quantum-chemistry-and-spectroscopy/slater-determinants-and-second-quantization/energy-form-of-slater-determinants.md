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
- [Kinetic energy of a Slater determinant](slater-determinant-kinetic-energy.md)

## Expansion

### Required form-domain statement

Fix the nuclei and a finite orthonormal family $\{\varphi_p\}_{p\in P}$ in $\mathcal A_1(R)$. Assume that for all $p,q\in P$,

$$
\iint \frac{|\varphi_p(x_1)|^2|\varphi_q(x_2)|^2}{|r_1-r_2|}\,dx_1\,dx_2<\infty,
$$

where $x_a$ is the position–spin variable with spatial part $r_a$, and integration includes summation over spin. Write $h_{pq}=h(\varphi_p,\varphi_q)$ for the one-electron form entries and use $g_{pqrs}$ as in the statement.

1. Every Slater determinant of $N\ge1$ distinct members belongs to $\mathcal A_N(R)$. The linked kinetic identity gives finite kinetic energy, and antisymmetry follows from the determinant definition. The separate-variable Sobolev rule remains a prerequisite for computing the weak gradients term by term: each derivative of a tensor product in coordinate $r_i$ differentiates only the factor in that coordinate. To establish Coulomb integrability, bound the squared normalized determinant by the sum of the squared permutation products using Cauchy–Schwarz. Integrate each product by Fubini against the nuclear or pair weight; this reduces to a one-orbital attraction integral or an assumed pair integral, multiplied by the squared norms of the spectator orbitals.
2. For any two such determinants, $\mathcal E_R(\Phi,\Psi)$ equals the Slater–Condon expression with these form entries. In particular, for occupied orbitals indexed by $1,\ldots,N$,

    $$
    E_R(\Phi)=\sum_{i=1}^N h_{ii}+\sum_{1\le i<j\le N}(g_{ijij}-g_{ijji}).
    $$

    A same-row single replacement of $i$ by $k$ gives $h_{ik}+\sum_{j=1}^N(g_{ijkj}-g_{ijjk})$; same-row replacements of $i,j$ by $k,l$ give $g_{ijkl}-g_{ijlk}$; three or more replacements give zero. The two-electron sum is empty for $N=1$. Justify the one-electron antisymmetrizer calculation for the sum of kinetic and attraction forms, rather than for an operator on the ket: use the weak derivatives of the permutation products for the kinetic cross terms and the common orthonormal orbitals for the spectator pairings. For repulsion, justify the two-electron multiplication calculation for the Coulomb weight using weighted Cauchy–Schwarz for the mixed integrals and the ordered-row direct-minus-exchange convention. The diagonal kinetic identity alone does not establish these form matrix elements.

### Schwartz specialization and operator pairing

For Schwartz spin components, verify the admissibility and pair-integral hypotheses. For each fixed spin assignment, the finite determinant expansion is Schwartz in all position variables, so its Laplacian belongs to $L^2$. To put each Coulomb product in $L^2$, use $r_i-R_A$ for nuclear attraction and $r_i-r_j$ for pair repulsion. The squared reciprocal is locally integrable in the three singular coordinates; rapid decay controls the spectator integrations, and the reciprocal is bounded away from the singularity. This gives $\hat H_{\mathrm{el}}\Psi\in L^2$. Integration by parts then identifies $\mathcal E_R(\Phi,\Psi)$ with the literal $L^2$ pairing $\langle\Phi,\hat H_{\mathrm{el}}\Psi\rangle$, to which the linked operator rules also apply. This specialization does not imply the form-domain statement: a compactly supported $H^1$ orbital may have finite Coulomb integrals and a jump in a first derivative, with no square-integrable distributional Laplacian.

## Sources

- Krzysztof Szalewicz et al., *Advanced Molecular Science: Electronic Structure Theory*, lecture notes, University of Delaware (dated December 17, 2017), §IV.B, Eqs. (22)–(31) (pp. 21–22). [physics.udel.edu/~szalewic/teach/838-17/lectures.pdf](https://www.physics.udel.edu/~szalewic/teach/838-17/lectures.pdf)
- Mathieu Lewin, Elliott H. Lieb and Robert Seiringer, *Universal Functionals in Density Functional Theory*, chapter in *Density Functional Theory — Modeling, Mathematical Analysis, Computational Methods, and Applications*; numbers from arXiv:1912.10424v4, §2.1, Eq. (3) and the display after it (energy space), and §2.4, Eqs. (19)–(20) (determinants of $H^1$ orbitals and their kinetic energy). <https://arxiv.org/abs/1912.10424v4>
- Jack Simons and Jeff Nichols, *Quantum Mechanics in Chemistry* (Oxford University Press, 1997), open edition on LibreTexts, §11.3 'The Slater–Condon Rules', rules i–v. [LibreTexts §11.3](https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/Quantum_Mechanics__in_Chemistry_(Simons_and_Nichols)/11%3A_Evaluating_the_Matrix_Elements_of_N-electron_Wavefunctions/11.03%3A_The_Slater-Condon_Rules)
