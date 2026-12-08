# The bounded-below cyclic fixed-point pullback

Let $p$ be prime, $n\ge 1$, $G=C_{p^n}$, and $H=C_p\subseteq G$, with quotient $Q=G/H$. Let $X$ be a genuine $G$-spectrum with bounded-below underlying spectrum, and let $UX$ denote its underlying spectrum with $G$-action. There is a canonical homotopy pullback square of spectra:

$$
\begin{array}{ccc}
X^{G} & \longrightarrow & (\Phi^{H}X)^{Q} \\
\downarrow & & \downarrow \\
(UX)^{hG} & \longrightarrow & ((UX)^{tH})^{hQ}.
\end{array}
$$

The upper map is the passage from genuine to geometric $H$-fixed points, followed by genuine $Q$-fixed points, using transitivity of genuine fixed points for $X^G$. The left map is the genuine-to-Borel fixed-point comparison. The lower map is the composite of $(UX)^{hG}\simeq ((UX)^{hH})^{hQ}$ and the relative fixed-points-to-Tate map after taking $Q$-homotopy fixed points. The right map is the composite of the genuine-to-Borel comparison $(\Phi^{H}X)^Q\to (U\Phi^H X)^{hQ}$ and the map on $Q$-homotopy fixed points of the canonical residual map $U\Phi^{H}X\to (UX)^{tH}$. The residual map is induced by the unit of Borel completion, by taking geometric $H$-fixed points and identifying the result on the Borel completion with the relative Tate spectrum. For $n=1$, $Q=1$ and the $Q$-fixed-point operations do nothing.

## Proof sketch

Start with the natural Borel pullback with lower right corner $(UX)^{tG}$ from Lemma II.4.5. The prime-power comparison of Lemma II.4.1 is the map $(UX)^{tG}\to ((UX)^{tH})^{hQ}$ and identifies the two maps from $(UX)^{hG}$ by the norm diagram. It is an equivalence by boundedness below. On the right the new composite is the residual comparison just described: the Borel-completion unit gives the map on geometric fixed points, and its $Q$-fixed-point comparison yields the right arrow in the square. Thus the square remains a pullback.

## Depends on

- [Borel completion and its fixed-point comparison](../../../../homotopy-theory/equivariant-homotopy-theory/fixed-points-and-burnside-rings/geometric-and-categorical-fixed-points/borel-completion-fixed-point-comparison.md)
- [Geometric fixed points with a residual quotient action](../../../../homotopy-theory/equivariant-homotopy-theory/quotient-fixed-points-and-inflation/normal-subgroup-geometric-fixed-points.md)
- [Relative homotopy fixed points of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-homotopy-fixed-points.md)
- [The relative Tate spectrum of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-tate-spectrum.md)

## Proof depends on

- [The cyclic prime-power Borel pullback](cyclic-prime-power-borel-pullback.md)
- [Bounded-below prime-power Tate comparison](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/cyclic-prime-power-comparisons/bounded-below-prime-power-tate-comparison.md)

## Sources

- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published text](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), Proposition II.4.6 and Lemma II.4.5, p. 263; Lemma II.4.1 and its norm diagram, pp. 261–262; Proposition II.2.13 and the discussion after it, pp. 254–255, for the Borel isotropy comparison, also used with residual action in the proof of Proposition II.3.2, p. 258.
