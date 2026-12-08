# p-completion of the circle Tate spectrum

Let $p$ be prime, let $\mathbb T=\mathbb R/\mathbb Z$, and let $X\in\operatorname{Fun}(B\mathbb T,\mathrm{Sp})$ have bounded-below underlying spectrum. Use the suspended circle norm to form $X^{t\mathbb T}$. Form $X^{tC_p}$ with its residual $\mathbb T/C_p$-action from the extension $C_p\to\mathbb T\to\mathbb T/C_p$. The canonical comparison

$$
c_p(X):X^{t\mathbb T}\longrightarrow (X^{tC_p})^{h(\mathbb T/C_p)}
$$

exhibits the target as the $p$-completion of the source: the target is $p$-complete and $c_p(X)$ induces an equivalence after reduction modulo $p$. The notation $(X^{tC_p})^{h\mathbb T}$ in the cited source uses transport along the $p$th-power identification $\mathbb T/C_p\cong\mathbb T$.

## Proof sketch

The comparison is the top arrow in the square of Lemma II.4.2. The finite Tate term is $p$-complete by Lemma I.2.9, so its residual homotopy fixed points are $p$-complete as well. Restrict those fixed points to the Prüfer quotient and express the latter as the limit of fixed points over the finite cyclic quotients $C_{p^n}/C_p$ for $n\geq1$. The right vertical map in the square is this restriction and limit comparison. Its bottom map is the limit of the canonical equivalences from Lemma II.4.1. Thus it remains to check the canonical restriction map $X^{t\mathbb T}\to\lim_n X^{tC_{p^n}}$ modulo $p$.

As in the proof of Lemma II.4.2, use the Postnikov argument of Lemma I.2.6 to reduce to a bounded spectrum, then by a finite filtration and a two-term torsion-free resolution to a torsion-free Eilenberg–Mac Lane coefficient $HM$, up to suspension. The circle action on a single coefficient group is trivial. Its circle Tate homotopy is $M$ in even degrees and zero in odd degrees; finite $C_{p^n}$-Tate has $M/p^n$ in even degrees and zero in odd degrees. Lemma I.4.4 supplies reduction modulo $p^n$ on the restriction maps. The transition maps on those quotients are surjective, and their inverse limit computes completion. This proves the required $p$-equivalence.

## Depends on

- [The circle Tate spectrum and shifted norm](../../../../../../AlgebraicGeometry/prismatic-and-syntomic-cohomology/syntomic-and-spectral-comparisons/circle-tate-spectrum.md)
- [The relative Tate spectrum of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-tate-spectrum.md)
- [P-complete objects in a stable category](../../../stable-structure/stable-limits-and-exactness/p-complete-stable-category.md)

## Proof depends on

- [p-completeness of bounded-below cyclic Tate spectra](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/bounded-below-cyclic-tate-p-completeness.md)
- [Circle and Prüfer fixed points of a bounded-below cyclic Tate input](cyclic-tate-circle-prufer-fixed-point-comparison.md)
- [Prüfer homotopy fixed points as a limit of finite cyclic fixed points](prufer-homotopy-fixed-points-as-cyclic-limit.md)
- [Bounded-below prime-power Tate comparison](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/cyclic-prime-power-comparisons/bounded-below-prime-power-tate-comparison.md)

## Expansion

Use the canonical restriction maps to assemble the comparison with the inverse limit of finite Tate spectra. The construction must preserve the residual quotient-circle action. Use the Prüfer fixed-point limit after identifying the quotients $C_{p^n}/C_p\cong C_{p^{n-1}}$ for $n\geq1$. Establish the coefficient calculation used in the Postnikov reduction.

## Sources

- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published text](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), Lemma II.4.2 and its proof, p. 262; Lemma II.4.1, p. 261, for finite prime-power stages; Corollary I.4.3 and Lemma I.4.4, pp. 238–239, for the circle Tate restriction and the coefficient computation.
