# Finite cyclic Borel geometric fixed points and residual Tate

Let $p$ be prime, $n\geq 1$, $G=C_{p^n}$, $N=C_p$, and $Q=G/N$. Write
$q:BG\to BQ$ for the quotient, $\beta_G$ for genuine Borel completion, and
$U_Q$ for passage from genuine $Q$-spectra to spectra with $Q$-action. For every
$Y\in\operatorname{Fun}(BG,\mathrm{Sp})$ there is a natural equivalence

$$
U_Q\Phi^N\beta_G Y\simeq
\operatorname{cofib}\bigl(q_!Y\xrightarrow{\mathrm{Nm}_q}q_*Y\bigr)
\quad\text{in }\operatorname{Fun}(BQ,\mathrm{Sp}).
$$

Here $\mathrm{Nm}_q$ is the relative norm over $BQ$; no boundedness condition on
$Y$ is required.

## Proof sketch

Every nontrivial subgroup of $G$ contains $N$. Thus the family $\Gamma_N$ of
$N$-free stabilizers is $\{1\}$, and the $N$-Borel right adjoint of Quigley–Shah
is $\beta_G$. The quotient of orbits sends $G/1$ to $Q/1$ and sends each right
translation to the translation by its image. The full subgroupoids on these
free orbits in the opposite orbit categories are $BG$ and $BQ$, with quotient
functor $q$ and spectrum coefficients $\mathrm{Sp}$. Restricting both
parameterized Kan extensions and the diagonal construction of their norm to
these subgroupoids gives $q_!$, $q_*$ and $\mathrm{Nm}_q$. The diagonal, finite
sum-to-product map and Beck–Chevalley identifications restrict along the entire
subgroupoid, including its automorphisms, not just along the underlying fiber
$BN$. Restriction is exact, so it commutes with the norm cofiber.

Theorem 4.29 identifies the parameterized norm cofiber, in genuine $Q$-spectra,
with $\Psi^N(\beta_GY\wedge\widetilde E\Gamma_N)$, where $\Psi^N$ denotes
quotient-valued categorical fixed points and $\widetilde E\Gamma_N$ is the
isotropy-separation cofiber. Since $\Gamma_N$ is precisely the family of
subgroups not containing $N$, this is the geometric localization: on that
local object $\Psi^N$ agrees with $\Phi^N$, and localization does not change
$\Phi^N\beta_GY$. Applying $U_Q$ yields the stated equivalence.

The comparisons commute with restriction from $C_{p^n}$ to $C_{p^m}$ for
$1\leq m\leq n$, where $C_p$ is the same subgroup of both groups. The
recollement norm restricts by Observation 4.34. On Borel diagrams the
classifying-space square for these inclusions and the quotient maps is a
pullback, so the relative norm cofiber restricts by Beck–Chevalley.

## Depends on

- [Borel completion and its fixed-point comparison](../../../../homotopy-theory/equivariant-homotopy-theory/fixed-points-and-burnside-rings/geometric-and-categorical-fixed-points/borel-completion-fixed-point-comparison.md)
- [Geometric fixed points for a normal subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/quotient-fixed-points-and-inflation/normal-subgroup-geometric-fixed-points.md)
- [The relative Tate spectrum of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-tate-spectrum.md)

## Proof depends on

- [Geometric fixed points as isotropy localization](../../../../homotopy-theory/equivariant-homotopy-theory/fixed-points-and-burnside-rings/geometric-and-categorical-fixed-points/geometric-fixed-points-as-isotropy-localization.md)

## Sources

- J. D. Quigley and Jay Shah, *On the parameterized Tate construction*, Journal of Topology 18 (2025), e70018 — [published article](https://doi.org/10.1112/topo.70018), Lemma 2.35 (p. 26), Definition 3.16 and Lemma 3.17 (p. 42), Definition 3.21 and Theorem 3.24 (pp. 43–45), Corollary 3.26 (p. 46), Lemma 4.4 and Observation 4.8 (pp. 48–50), Definition 4.24 (p. 56), Theorem 4.29 and Remark 4.32 (p. 58), and Observation 4.34 (p. 59).
- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Construction I.1.7, Definition I.1.10, Example I.1.12 and Definition I.1.13 (pp. 216–218), and Proposition II.2.14 (p. 255).
