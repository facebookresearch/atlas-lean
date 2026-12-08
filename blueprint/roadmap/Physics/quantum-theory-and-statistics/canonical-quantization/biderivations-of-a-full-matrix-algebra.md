# Biderivations of a full matrix algebra

On the algebra of complex $n \times n$ matrices with $n \ge 2$, every bilinear map obeying the Leibniz rule in each argument is a fixed complex multiple of the commutator $xy - yx$. This is the matrix-algebra case of the theorem that biderivations of noncommutative prime rings are inner.

**Theorem.** Let $n \ge 2$ and let $B : M_n(\mathbb C) \times M_n(\mathbb C) \to M_n(\mathbb C)$ be a $\mathbb C$-bilinear map such that for all matrices $x, y, z$

$$
B(xy, z) = B(x, z)\, y + x\, B(y, z), \qquad B(x, yz) = B(x, y)\, z + y\, B(x, z) .
$$

Then there is a unique $\lambda \in \mathbb C$ with

$$
B(x, y) = \lambda\, (xy - yx) \quad \text{for all } x, y \in M_n(\mathbb C) .
$$

Conversely, for every $\lambda \in \mathbb C$ the map $(x, y) \mapsto \lambda(xy - yx)$ obeys both rules. Antisymmetry of $B$ is not assumed; it follows. In Dirac's normalization $xy - yx = i\hbar\, B(x, y)$, that is $\lambda = 1/(i\hbar)$, and $B(x, y)$ is Hermitian for all Hermitian $x, y$ exactly when $\lambda \in i\mathbb R$. The hypothesis $n \ge 2$ is needed: for $n = 1$ every commutator vanishes, the conclusion would force $B = 0$, and the proof below has no invertible commutator to divide by.

Together with [the vanishing trace of a finite-dimensional commutator](../../quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/no-finite-dim-canonical-commutator.md), the theorem shows that no such bracket on $M_n(\mathbb C)$ can give the canonical value $B(q, p) = 1$ for a position–momentum pair: the canonical relations of matrix mechanics need infinite matrices.

## Depends on

None.

## Proof depends on

- [Dirac's identity for quantum Poisson brackets](dirac-quantum-poisson-bracket-identity.md): $B(u_1, v_1)(u_2 v_2 - v_2 u_2) = (u_1 v_1 - v_1 u_1) B(u_2, v_2)$ for every pair of pairs

## Expansion

1. *An invertible commutator.* Let $D = \operatorname{diag}(0, 1, \dots, n-1)$ and let $S$ be the cyclic shift, $S e_j = e_{j+1}$ with indices mod $n$. Then $C_0 = DS - SD$ sends $e_j$ to $e_{j+1}$ for $j < n - 1$ and $e_{n-1}$ to $-(n-1)\, e_0$, so $C_0$ is invertible since $n \ge 2$.
2. *A right factor.* Dirac's identity with $(u_2, v_2) = (D, S)$ gives $B(x, y)\, C_0 = (xy - yx)\, B(D, S)$, so $B(x, y) = (xy - yx)\, c$ with $c = B(D, S)\, C_0^{-1}$.
3. *The factor is central.* Substituting this form into Dirac's identity with $(u_1, v_1) = (D, S)$ gives $C_0\, c\, [u, v] = C_0\, [u, v]\, c$, so $c$ commutes with every commutator. For $i \ne j$ the matrix unit $E_{ij}$ equals $E_{ii} E_{ij} - E_{ij} E_{ii}$, so $c$ commutes with every off-diagonal matrix unit and is scalar; Mathlib states this last step, at the linked revision, as [`Matrix.mem_range_scalar_of_commute_single`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Matrix/Basis.lean).
4. *Uniqueness.* $C_0 \ne 0$, so $\lambda$ is determined by $B(D, S) = \lambda C_0$. The converse is the Leibniz rule $[xy, z] = x[y, z] + [x, z]y$ of the commutator.

The general theorem behind this one, that a biderivation of a noncommutative prime ring is a central multiple of the commutator, is due to Brešar, Martindale and Miers.

## Sources

Support (read for this page):

- C. Martín González, J. Repka and J. Sánchez-Ortega, "Automorphisms, σ-biderivations and σ-commuting maps of triangular algebras", [arXiv:1312.3980v2](https://arxiv.org/abs/1312.3980v2), Section 1: every biderivation (bilinear, a derivation in each argument) of a noncommutative prime ring is inner, $\lambda[x, y]$ with $\lambda$ central, citing Brešar, Martindale and Miers.

Attribution (originals were not consulted; cited for attribution only):

- P. A. M. Dirac, "The fundamental equations of quantum mechanics", *Proceedings of the Royal Society of London A* 109 (1925), 642–653, [doi:10.1098/rspa.1925.0150](https://doi.org/10.1098/rspa.1925.0150)
- M. Brešar, W. S. Martindale and C. R. Miers, "Centralizing maps in prime rings with involution", *Journal of Algebra* 161 (1993), 342–357, [doi:10.1006/jabr.1993.1223](https://doi.org/10.1006/jabr.1993.1223)
- M. Brešar, "On generalized biderivations and related maps", *Journal of Algebra* 172 (1995), 764–786, [doi:10.1006/jabr.1995.1069](https://doi.org/10.1006/jabr.1995.1069)

Scope: the case $M_n(\mathbb C)$, $n \ge 2$, is a proposed specialization of the cited prime-ring theorem ($M_n(\mathbb C)$ is simple, hence prime, with center $\mathbb C\,1$); Dirac's proportionality of the bracket to the commutator is attribution, and the page does not claim that Dirac proved this classification.
