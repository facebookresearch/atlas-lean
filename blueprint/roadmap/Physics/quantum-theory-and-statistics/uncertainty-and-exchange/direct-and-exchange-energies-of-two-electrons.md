# Direct and exchange energies of two electrons

For two particles in orthonormal orbitals $a \ne b$ with a swap-symmetric interaction, the symmetric and antisymmetric orbital combinations have energies $\varepsilon_a + \varepsilon_b + J \pm K$, with direct integral $J$ and exchange integral $K$; with spin, this splitting is the coupling $-\tfrac K2(1 + \sigma_1 \cdot \sigma_2)$.

**Theorem.** Let $\iota$ be a finite set of orbital labels, $\mathcal H = \mathbb C^\iota$ with its standard inner product, and $\mathcal H_2 = \mathbb C^{\iota \times \iota}$, with $(u \otimes v)(i, j) = u_i v_j$ and the swap $(P\Psi)(i, j) = \Psi(j, i)$. Let $h$ be a Hermitian operator on $\mathcal H$, $V$ a Hermitian operator on $\mathcal H_2$ with $PV = VP$, and

$$
H = h \otimes 1 + 1 \otimes h + V .
$$

Let $a, b \in \mathcal H$ be orthonormal with $h a = \varepsilon_a a$ and $h b = \varepsilon_b b$, and put $\Psi_\pm = \tfrac{1}{\sqrt 2}(a \otimes b \pm b \otimes a)$,

$$
J = \langle a \otimes b, V (a \otimes b) \rangle, \qquad K = \langle b \otimes a, V (a \otimes b) \rangle .
$$

1. $J, K \in \mathbb R$, $\|\Psi_\pm\| = 1$, $P\Psi_\pm = \pm \Psi_\pm$ and $\langle \Psi_+, H \Psi_- \rangle = 0$.
2. $\langle \Psi_\pm, H \Psi_\pm \rangle = \varepsilon_a + \varepsilon_b + J \pm K$.
3. If $V$ is multiplication by a real symmetric function $v(i, j) = v(j, i)$, then $J = \sum_{i,j} v(i,j)\, |a_i|^2 |b_j|^2$ and $K = \sum_{i,j} v(i,j)\, \rho_i\, \overline{\rho_j}$ with $\rho_i = a_i \overline{b_i}$.
4. Let $W \subseteq \mathcal H_2 \otimes (\mathbb C^2 \otimes \mathbb C^2)$ be the four-dimensional span of $\Psi_+ \otimes \chi$ for $\chi$ the spin singlet and $\Psi_- \otimes \chi$ for $\chi$ in the spin triplet subspace; these states are antisymmetric under exchanging orbital and spin labels together. Identify $W$ with $\mathbb C^2 \otimes \mathbb C^2$ by $\Psi_\pm \otimes \chi \mapsto \chi$. Then the compression of $H \otimes 1$ to $W$ is the spin operator $(\varepsilon_a + \varepsilon_b + J)\, 1 - \tfrac K2 (1 + \sigma_1 \cdot \sigma_2)$.

Part 4 is the spin-operator form of the singlet–triplet splitting through the exchange integral, as in the support source; the names of Heisenberg and Dirac attach to it as attribution. Part 2 gives exact expectation values; reading them as approximate energy levels of $H$ is first-order perturbation theory in $V$, an approximation the theorem does not assert. The same computation holds for wave functions on $\mathbb R^3$ with a symmetric interaction potential.

## Depends on

- [Spin-exchange operator identity](spin-exchange-operator-identity.md): the eigenvalues $1$ and $-3$ of $\sigma_1 \cdot \sigma_2$ on triplet and singlet, used to state part 4

## Proof depends on

- [Spin-exchange operator identity](spin-exchange-operator-identity.md): $\sigma_1 \cdot \sigma_2 = 2P_{12} - 1$ on spin space, which identifies the spin operator of part 4 on each spin sector

## Expansion

$P$ is unitary and swaps $a \otimes b$ and $b \otimes a$, so $\langle b \otimes a, V(b \otimes a) \rangle = J$ and $\overline K = \langle a \otimes b, V(b \otimes a) \rangle = \langle P(b \otimes a), V P(a \otimes b) \rangle = K$; hence $J, K$ real. Both products are eigenvectors of $h \otimes 1 + 1 \otimes h$ with eigenvalue $\varepsilon_a + \varepsilon_b$, and expanding $\langle \Psi_\pm, V \Psi_\pm \rangle$ gives $\tfrac12(2J \pm 2K)$. $H$ commutes with $P$, and eigenvectors of the unitary $P$ for different eigenvalues are orthogonal, which gives $\langle \Psi_+, H\Psi_- \rangle = 0$. Part 3 is the coordinate form of the two definitions. For part 4, the compression is diagonal in the basis $\Psi_+ \otimes \chi$, $\Psi_- \otimes \chi$ by part 1, with the entries of part 2, and $-\tfrac K2(1 + \sigma_1 \cdot \sigma_2)$ is $-K$ on triplets and $+K$ on the singlet.

## Sources

Support (read for this page):

- "Exchange interaction", *Wikipedia*, revision 1384732881, section "Exchange of spatial coordinates" ([permanent link](https://en.wikipedia.org/w/index.php?title=Exchange_interaction&oldid=1384732881)) and section "Inclusion of spin": the energies $E_0 + (C \pm J_{\rm ex})/(1 \pm \mathcal S^2)$ of the symmetric and antisymmetric combinations, with $\mathcal S = 0$ for orthogonal orbitals, and their spin-operator form.

Attribution (originals were not consulted; cited for attribution only):

- W. Heisenberg, "Mehrkörperproblem und Resonanz in der Quantenmechanik", *Zeitschrift für Physik* 38 (1926), 411–426, [doi:10.1007/BF01397160](https://doi.org/10.1007/BF01397160)
- P. A. M. Dirac, "Quantum mechanics of many-electron systems", *Proceedings of the Royal Society of London A* 123 (1929), 714–733, [doi:10.1098/rspa.1929.0094](https://doi.org/10.1098/rspa.1929.0094)
- W. Heisenberg, "Zur Theorie des Ferromagnetismus", *Zeitschrift für Physik* 49 (1928), 619–636, [doi:10.1007/BF01328601](https://doi.org/10.1007/BF01328601)

Scope: the finite-orbital operator setting is a proposed specialization of the support's two-electron computation; the sign of the exchange integral is not asserted.
