# Geometric fixed points of bounded-below Borel-complete circle spectra

Let $p$ be prime, let $Q=\mathbb T/C_p$, and write $q:B\mathbb T\to BQ$ for
the quotient. Let $X$ be Borel complete in the finite-family genuine circle
category, with bounded-below underlying spectrum, and write $Y=U_{\mathbb T}X$.
There is a natural equivalence

$$
U_Q\Phi^{C_p}X\simeq Y^{tC_p}
\quad\text{in }\operatorname{Fun}(BQ,\mathrm{Sp}).
$$

Here $Y^{tC_p}$ has the residual $Q$-action; the identification
$\rho_p:Q\xrightarrow{\sim}\mathbb T$, $zC_p\mapsto z^p$, expresses it as a
circle action. Moreover $\Phi^{C_p}X$ is itself Borel complete, so the
Borel unit $\Phi^{C_p}X\to\beta_Q(Y^{tC_p})$ is an equivalence of genuine
quotient spectra.

## Proof sketch

The proof of Nikolaus–Scholze Lemma II.6.6 identifies the underlying
quotient-action spectrum of $\Phi^{C_p}X$ with $Y^{tC_p}$, written there
using $\rho_p$. The lemma shows that the unit of Borel completion on
$\Phi^{C_p}X$ is an equivalence. To test the unit on geometric fixed
points, the proof uses Lemma II.6.1 for finite cyclic $p$-groups and
Lemma II.6.7 and the Borel-complete sphere module argument for the other
finite subgroups.

For the unrestricted comparison below, the proper Tate gluing model is the
composite of the Borel right adjoint, geometric $C_p$-fixed points, and
passage to the underlying $Q$-action (Ayala–Mazel-Gee–Rozenblyum, Observation
5.2.1 and Definition 5.2.3). The abstract recollement Tate object is the
cofiber of the free-to-Borel comparison (Antieau–Nikolaus, Definition 5.9).

## Depends on

- [Geometric fixed points in the selected circle universe](selected-circle-universe-geometric-fixed-model.md)
- [Borel completion of finite-family circle spectra](finite-family-circle-borel-completion.md)
- [The relative norm of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-norm.md)
- [The relative Tate spectrum of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-tate-spectrum.md)
- [Relative homotopy orbits of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-homotopy-orbits.md)
- [Relative homotopy fixed points of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-homotopy-fixed-points.md)

## Proof depends on

- [Tate objects in a stable recollement](recollement-tate-object.md)
- [The genuine norm has the homotopy norm as its Borel composite](../genuine-tc-comparisons/genuine-norm-borel-compatibility.md)

## Expansion

Identify the finite-family Borel and geometric functors in
the selected orthogonal circle universe with the corresponding
trivial-to-$C_p$ gluing. Justify any restriction used to pass to the two
strata, including its compatibility with the free and Borel adjoints.
Identify their $C_p$-fixed-point values with $q_!Y$ and $q_*Y$ and identify
the free-to-Borel map with $\mathrm{Nm}_q$ as a natural transformation over
$BQ$, before forgetting the quotient action. In particular, the target
for arbitrary $Y$ is

$$
U_Q\Phi^{C_p}\beta_{\mathbb T}Y\simeq
\operatorname{cofib}\bigl(q_!Y\xrightarrow{\mathrm{Nm}_q}q_*Y\bigr)
\quad\text{in }\operatorname{Fun}(BQ,\mathrm{Sp}).
$$

Identify the comparison for $X$ through the Borel unit with this
quotient-equivariant equivalence. A calculation only in the Prüfer or
finite cyclic family, or after forgetting the $Q$-action, does not give
the required comparison.

## Sources

- David Ayala, Aaron Mazel-Gee and Nick Rozenblyum, *Stratified Noncommutative Geometry*, Mem. Amer. Math. Soc. 297 (2024), no. 1485 — [published monograph](https://doi.org/10.1090/memo/1485), Theorem 5.1.27, Observation 5.2.1 and Definition 5.2.3 (compact-Lie gluing); Remark 5.2.4 describes the norm quotient under a finite ambient group hypothesis.
- Benjamin Antieau and Thomas Nikolaus, *Cartier modules and cyclotomic spectra*, J. Amer. Math. Soc. 34 (2021), 1–78, DOI 10.1090/jams/951 — [published article](https://doi.org/10.1090/jams/951), Definition 5.6 (p. 53) and Definition 5.9 (p. 55), and Example 5.7 (p. 53; prime-power finite stages, not the circle model).
- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published text](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), Construction I.1.7, Definition I.1.10, Example I.1.12 and Definition I.1.13, pp. 216–218; Definition II.2.15(ii), p. 256; the selected circle universe, p. 258; Lemma II.6.6 and proof, pp. 281–282 (bounded-below Borel-complete input), with Lemmas II.6.1 and II.6.7.
