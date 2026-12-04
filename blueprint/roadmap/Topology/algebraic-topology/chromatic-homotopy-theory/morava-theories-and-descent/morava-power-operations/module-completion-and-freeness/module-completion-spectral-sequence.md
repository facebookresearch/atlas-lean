# The module-completion spectral sequence

For any $E$-module spectrum $M$ there is a natural spectral sequence

$$E_2^{s,t}=L_s(\pi_tM)\Longrightarrow\pi_{s+t}LM,$$

with $E_2^{s,t}=0$ for $s>n$. It is conditionally and strongly convergent in the sense asserted by Rezk and the cited Hovey construction; no bounded-below hypothesis on $M$ is added.

## Proof sketch

Choose a free graded E*-resolution of π*M of finite length n; free terms may have arbitrary homogeneous basis cardinalities. Realize it as a length-n tower of exact triangles under M by lifting basis maps from suspension wedges of E and taking successive cofibres. Applying module localization gives an exact couple. Its E1 terms are L0 of the free resolution terms, so E2 is L_sπ*M. The length-n filtration is finite and supplies the stated conditional/strong convergence. This route is read in Hovey’s checked earlier companion Proposition2.7 and Theorem3.1; Rezk’s published Proposition3.3 supplies the settled exact theorem.

## Depends on

- [Derived maximal-ideal completion of coefficient modules](derived-maximal-ideal-completion.md)
- [K-local completion of a Morava E-module](../e-modules-and-completion/morava-e-module-completion.md)
- [Module page data of a spectral sequence](../../../../../../CategoryTheory/homological-algebra/module-spectral-sequences/module-spectral-sequence-page-data.md)

## Proof depends on

- [Derived completion on flat or finite modules](derived-completion-flat-and-finite.md)

## Expansion

finite-length homotopy-free E-module resolution and convergence exact-couple supports: source proof read in Hovey earlier companion and final theorem in Rezk; supporting free modules may have arbitrary rank. Do not replace finite-length by finite-rank for arbitraryM..

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proposition 3.3, p. 335 (arXiv v2 Proposition 3.7); Hovey2008 Proposition2.3..
- M. Hovey, Morava E-theory of filtered colimits, Trans.AMS360(2008)369–382; checked earlier author presentation Some spectral sequences in Morava E-theory, March1,2004. — [source edition](https://drewkh.folk.ntnu.no/hovey_ss.pdf), Theorem3.1 p15 and finite-length free resolution Proposition2.7 pp12–13 in the checked companion; Rezk published Proposition3.3 p335 independently settles the final statement and cites published Hovey Proposition2.3..
