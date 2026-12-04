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

- [Finite-length free graded coefficient resolutions](../free-completion-tower-proof/finite-length-free-coefficient-resolution.md)
- [The free coefficient-resolution cofiber tower](../free-completion-tower-proof/free-coefficient-resolution-cofiber-tower.md)
- [The finite localized free-tower spectral sequence](../free-completion-tower-proof/finite-localized-free-tower-spectral-sequence.md)
- [Derived completion on flat or finite modules](derived-completion-flat-and-finite.md)

## Expansion

finite-length homotopy-free E-module resolution and convergence exact-couple supports: source proof read in Hovey earlier companion and final theorem in Rezk; supporting free modules may have arbitrary rank. Do not replace finite-length by finite-rank for arbitraryM..

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379 — [publisher edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proposition 3.3, p.335, exact all-module theorem.
- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, Algebraic & Geometric Topology 15 (2015), 2065–2131 — [publisher edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Proposition3.12, p.2079, explicitly citing Hovey2008 Proposition2.3; the finite-height vanishing and conditional/strong convergence are stated here. AppendixA.4 p.2118 and A.6 pp.2118–2119 provide the derived-completion properties.
- M. Hovey, Some spectral sequences in Morava E-theory, earlier author presentation dated March1,2004 — [checked author draft](https://drewkh.folk.ntnu.no/hovey_ss.pdf), Proposition2.7 pp.12–13 and Theorem3.1 p.15. This is an inspected earlier proof companion, not an assertion that the original 2008 publisher PDF or its numbering was checked. The full free-resolution/exact-couple support remains required by the Expansion above.
