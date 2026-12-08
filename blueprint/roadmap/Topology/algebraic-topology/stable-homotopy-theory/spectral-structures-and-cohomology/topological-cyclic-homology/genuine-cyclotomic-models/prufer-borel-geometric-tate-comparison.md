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

In the proof of Proposition II.3.2, the underlying Prüfer spectrum of
$\Phi^{C_p}X$ maps to $(U_P X)^{tC_p}$ by taking geometric fixed points of
the Borel unit $X\to\beta_P U_P X$ and passing to the underlying action.
The proof identifies the resulting target $U_Q\Phi^{C_p}\beta_P U_P X$
with $(U_P X)^{tC_p}$ as a functor with the residual quotient action,
transported along the $p$th-power isomorphism. This comparison is on
all genuine Prüfer spectra, before imposing any cyclotomic structure.
For an arbitrary $Y$, take $X=\beta_P Y$ and use the counit
$U_P\beta_P Y\simeq Y$. Undoing the power transport gives the equivalence
over $BQ$, with $Y^{tC_p}$ the relative norm cofiber of Definition I.1.13.
The finite-stage norm calculation cited there is the Borel-unit square
after Proposition II.2.13, which takes genuine quotient fixed points.

## Depends on

- [Geometric Cp-fixed points of genuine Prüfer spectra](prufer-geometric-cp-fixed-points.md)
- [Borel completion for genuine Prüfer spectra](prufer-borel-completion-adjunction.md)
- [The relative Tate spectrum of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-tate-spectrum.md)

## Proof depends on

- [Tate spectra as genuine Borel isotropy localization](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/tate-as-genuine-borel-isotropy-localization.md)
- [The genuine norm has the homotopy norm as its Borel composite](../genuine-tc-comparisons/genuine-norm-borel-compatibility.md)

## Sources

- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published text](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), Construction I.1.7, Definition I.1.10, Example I.1.12 and Definition I.1.13, pp. 216–218 (transported norm and its cofiber); Proposition II.2.13 and the Borel-unit discussion, pp. 254–255; Definition II.2.15(i), p. 256; and the construction and proof of Proposition II.3.2, pp. 257–258 (identification with the residual action).
