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

Every nontrivial subgroup of $G$ contains $N$. Thus the family $\Gamma_N$
of $N$-free stabilizers is $\{1\}$, and the $N$-Borel right adjoint of
Quigley–Shah is $\beta_G$. In Definition 3.16 and Lemma 3.17, pull back
$\rho_N$ along the full subgroupoid on $Q/1$ in $\mathcal O_Q^{\mathrm{op}}$.
The pullback is the full subgroupoid on $G/1$ in $\mathcal O_G^{\mathrm{op}}$:
on right translations the orbit quotient sends $g$ to $gN$. Thus the
restricted map is $q:BG\to BQ$ with constant spectrum coefficients.

The pointwise Kan extensions of Quigley–Shah (Observations 4.2–4.3 and
Lemma 4.4) restrict along this pullback to $q_!$ and $q_*$. The restricted
diagonal is $BG\to BG\times_{BQ} BG$; the diagonal and adjunction construction
of the norm (Observation 4.8 and Definition 4.24) then gives the relative
norm $\mathrm{Nm}_q$ of Nikolaus–Scholze, Construction I.1.7 and Example I.1.12.
This computes the map in $\operatorname{Fun}(BQ,\mathrm{Sp})$.

Theorem 4.29 compares the norm sequences in genuine $Q$-spectra, and
Remark 4.32 identifies the cofiber with
$\Psi^N(\beta_GY\wedge\widetilde E\Gamma_N)$, where $\Psi^N$ denotes
quotient-valued categorical fixed points and $\widetilde E\Gamma_N$ is the
isotropy-separation cofiber. The ordinary-spectrum example at the end of
Observation 4.34 is the specialization to the trivial subgroup of $Q$.
Here $\Gamma_N$ is the family of subgroups not containing $N$, so $\Psi^N$
agrees with $\Phi^N$ on the localized object, and localization does not change
$\Phi^N\beta_GY$. Applying the exact functor $U_Q$ gives the stated equivalence.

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

- J. D. Quigley and Jay Shah, *On the parameterized Tate construction*, Journal of Topology 18 (2025), e70018 — [published article](https://doi.org/10.1112/topo.70018), Lemma 2.35 (p. 26), Definition 3.16 and Lemma 3.17 (p. 42), Definition 3.21 and Theorem 3.24 (pp. 43–45), Corollary 3.26 (p. 46), Observations 4.2–4.3 and Lemma 4.4 (pp. 46–49), Observation 4.8 (p. 50), Definition 4.24 (p. 56), Theorem 4.29 and Remark 4.32 (p. 58), and Observation 4.34 (p. 59).
- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Construction I.1.7, Definition I.1.10, Example I.1.12 and Definition I.1.13 (pp. 216–218), and Proposition II.2.14 (p. 255).
