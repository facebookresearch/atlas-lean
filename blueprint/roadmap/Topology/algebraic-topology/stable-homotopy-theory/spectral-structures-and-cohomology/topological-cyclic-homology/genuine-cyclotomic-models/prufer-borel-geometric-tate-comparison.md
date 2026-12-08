# The naive geometric fixed points of Prüfer Borel completion are relative Tate

For a prime $p$, put $P=C_{p^\infty}$ and $Q=P/C_p$, and let
$q:BP\to BQ$ be the quotient. For $Y\in\operatorname{Fun}(BP,\mathrm{Sp})$
there is a natural equivalence

$$
U_Q\Phi^{C_p}\beta_P Y\simeq \operatorname{cofib}\bigl(q_!Y\xrightarrow{\mathrm{Nm}_q}q_*Y\bigr)
\quad\text{in }\operatorname{Fun}(BQ,\mathrm{Sp}).
$$

Transport along the $p$th-power isomorphism $Q\cong P$ gives the action
used in the associated $p$-cyclotomic spectrum.

## Proof sketch

The Borel and geometric constructions are formed on the compatible
finite cyclic stages of Definition II.2.15(i). For $G=C_{p^n}$, the
Borel-unit square following Proposition II.2.13 identifies the absolute
norm after taking genuine $G/C_p$-fixed points. The comparison needed here
is before taking those fixed points: retain the quotient transport on the
$C_p$-norm and take its cofiber in the category of $G/C_p$-actions. The
identification used in Proposition II.3.2 is on the underlying spectrum
with $Q$-action, not just its underlying ordinary spectrum.

For $n\geq 1$ restrict $Y$ to $C_{p^n}$ and apply the finite cyclic
Borel-geometric comparison with residual $Q_n=C_{p^n}/C_p$-action. Those
equivalences are compatible with the stage restrictions: the recollement
norm restricts along inclusions containing $C_p$, and the quotient
classifying-space squares pull back the norm by Beck–Chevalley. Since the
filtered colimits of the classifying spaces of the two groups in these
stages are $BP$ and $BQ$, the quotient-action functor categories are the
corresponding limits of the stage functor categories. The compatible stage
equivalences give the displayed equivalence over $BQ$.

## Depends on

- [Geometric Cp-fixed points of genuine Prüfer spectra](prufer-geometric-cp-fixed-points.md)
- [Borel completion for genuine Prüfer spectra](prufer-borel-completion-adjunction.md)
- [The relative Tate spectrum of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-tate-spectrum.md)

## Proof depends on

- [Finite cyclic Borel geometric fixed points and residual Tate](finite-cyclic-residual-borel-tate.md)
- [Tate spectra as genuine Borel isotropy localization](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/tate-as-genuine-borel-isotropy-localization.md)
- [The genuine norm has the homotopy norm as its Borel composite](../genuine-tc-comparisons/genuine-norm-borel-compatibility.md)

## Sources

- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published text](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), Construction I.1.7, Definition I.1.10, Example I.1.12 and Definition I.1.13, pp. 216–218 (transported norm and its cofiber); Proposition II.2.13 and the Borel-unit discussion, pp. 254–255; Definition II.2.15(i), p. 256; and the construction and proof of Proposition II.3.2, pp. 257–258 (identification with the residual action).
- J. D. Quigley and Jay Shah, *On the parameterized Tate construction*, Journal of Topology 18 (2025), e70018 — [published article](https://doi.org/10.1112/topo.70018), Theorem 4.29 and Remark 4.32 (p. 58), and Observation 4.34 (p. 59), for the finite quotient-action comparison and compatibility with restriction.
