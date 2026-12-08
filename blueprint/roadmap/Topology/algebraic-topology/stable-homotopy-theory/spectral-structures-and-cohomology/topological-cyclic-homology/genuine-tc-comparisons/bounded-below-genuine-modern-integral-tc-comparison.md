# Bounded-below genuine and modern integral TC agree

For genuine integral cyclotomic X with bounded-below underlying spectrum, its associated modern cyclotomic spectrum uX satisfies a canonical natural equivalence $\mathrm{TC}^{\mathrm{gen}}(X)\simeq\mathrm{TC}(uX)$.

## Proof sketch

Use the defining pullback for genuine integral TC. Its bottom row extends to a fiber sequence by taking the product of the $p$-completions of the genuine $p$-typical fiber sequences for the genuine Prüfer restrictions of $X$. For each $p$, the natural map on the right-hand term is

$$
(Y^{tC_p})^{h(\mathbb T/C_p)}\longrightarrow
\big((Y^\wedge_p)^{tC_p}\big)^{h(C_{p^\infty}/C_p)},\qquad Y=U_{\mathbb T}X.
$$

It is induced by the completion unit and restriction along the inclusion of quotients. It is an equivalence by Lemma I.2.9 and the $p$-complete fixed-point comparison: boundedness is on $Y$, and $Y^{tC_p}$ is $p$-complete. The quotient Frobenius and canonical map restrict to the arrows in the lower fiber sequence. The defining pullback identifies its fiber with the integral TC fiber.

## Depends on

- [Genuine integral topological cyclic homology](genuine-integral-topological-cyclic-homology.md)
- [From bounded-below genuine integral cyclotomic spectra to modern ones](../genuine-cyclotomic-models/genuine-to-modern-integral-cyclotomic-functor.md)
- [Topological cyclic homology from the cyclotomic sphere](../cyclotomic-spectra-and-tc-maps/topological-cyclic-homology.md)
- [Prüfer restriction of a genuine integral cyclotomic spectrum](../genuine-cyclotomic-models/genuine-integral-to-p-cyclotomic-prufer-restriction.md)

## Proof depends on

- [Bounded-below genuine and modern p-typical TC agree](bounded-below-genuine-modern-p-tc-comparison.md)
- [p-completeness of bounded-below cyclic Tate spectra](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/bounded-below-cyclic-tate-p-completeness.md)
- [p-completion preserves boundedness below](../completion-and-fixed-point-comparisons/p-completion-preserves-boundedness-below.md)
- [p-completion commutes with homotopy fixed points](../completion-and-fixed-point-comparisons/p-completion-commutes-with-homotopy-fixed-points.md)
- [Circle and Prüfer fixed points of a bounded-below cyclic Tate input](../completion-and-fixed-point-comparisons/cyclic-tate-circle-prufer-fixed-point-comparison.md)
- [The integral TC fiber formula](../cyclotomic-spectra-and-tc-maps/integral-tc-fiber-formula.md)

## Sources

- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem II.4.11 and proof, p. 267; Lemma I.2.9, p. 224.
- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409, [published edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), proof of Proposition II.3.4, p. 259, for the genuine Prüfer restrictions in the lower fiber sequence.
