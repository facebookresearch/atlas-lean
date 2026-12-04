# A finite localized free tower gives the completion spectral sequence

Apply exact E-module K(n)-localization to the finite free-resolution cofiber tower. Its exact couple gives an E0-linear homological spectral sequence E1^(s,t)=(L0P_s)_t, with d1=L0 of the coefficient-resolution differential and E2^(s,t)=(L_sπ_*M)_t. It abuts to π_(s+t)LK M with finite filtration F_sπ_k=ker(π_kLK M→π_kLK Y_(s+1)), F_(−1)=0 and F_d=π_kLK M. Consequently it is strongly convergent, with no bounded-below assumption on M. The chosen even periodicity makes it a graded E*-module spectral sequence.

## Proof sketch

Localization preserves the cofiber sequences. The free completion comparison identifies the layer homotopy with L0P_s and identifies the first differential with L0 of the original differential. Taking layer homology gives the derived functors L_s by the actual free coefficient resolution. The exact-couple cycles/boundaries identify its stable terms with the displayed kernel-filtration quotients. The tower terminates at zero after d+1 stages, so the filtration is exhaustive, separated and finite; every bidegree stabilizes and there is no inverse-limit completion obstruction. Naturality for maps of towers follows from maps of their exact couples. For the full all-module natural theorem, use the source free-resolution comparison rather than assuming arbitrary representative choices are strictly functorial.

## Depends on

- [free coefficient resolution cofiber tower](free-coefficient-resolution-cofiber-tower.md)
- [derived maximal ideal completion](../module-completion-and-freeness/derived-maximal-ideal-completion.md)
- [module spectral sequence page data](../../../../../../CategoryTheory/homological-algebra/module-spectral-sequences/module-spectral-sequence-page-data.md)

## Proof depends on

- [free morava module completion homotopy](free-morava-module-completion-homotopy.md)

## Expansion

Finite tower exact-couple cycles/boundaries and resolution-comparison naturality. Actual source formulas and finite-filtration argument are given. Reuse the proper module exact-couple construction; no generic unexpanded spectral-sequence definition alone clears it.

## Sources

- A.D.Elmendorf, I.Kriz, M.A.Mandell and J.P.May, Rings, Modules, and Algebras in Stable Homotopy Theory, AMS Mathematical Surveys and Monographs47(1997). — [checked edition](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), IV§5 equations5.3–5.4, p.83, and finite-tower specialization of the exact-couple filtration/convergence argument pp.83–84; comparison maps p.84.
- T.Barthel and M.Frankland, Completed power operations for Morava E-theory, AGT15(2015)2065–2131, DOI10.2140/agt.2015.15.2065. — [checked edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Proposition3.12 p.2079, actual published all-module completion spectral sequence and finite-height strip.
