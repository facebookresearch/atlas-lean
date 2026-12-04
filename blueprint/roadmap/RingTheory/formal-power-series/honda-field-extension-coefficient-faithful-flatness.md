# Honda coefficient field extension is faithfully flat

For the standard Honda height-n coefficient rings A=W(F_(p^n))[[u_1,...,u_(n-1)]] and B=W(L)[[u_1,...,u_(n-1)]], with L an algebraically closed characteristic-p extension and n>=1, the natural coefficient map A->B is faithfully flat.

## Proof sketch

A and B are complete Noetherian local rings with regular parameter systems p,u_1,...,u_(n-1). The residue-field Koszul resolution for A stays exact after tensoring with B, so Tor_1^A(A/m,B)=0. The Noetherian local flatness criterion, with B finite as a module over itself, gives flatness; a flat local map is faithfully flat.

## Depends on

- [Lubin–Tate representability](lubin-tate-deformation-representability.md)

## Sources

- The Stacks Project, fixed commit a04446e57ec1fbc252a871afcec7752fb2807b14 — [source edition](https://github.com/stacks/stacks-project/tree/a04446e57ec1fbc252a871afcec7752fb2807b14), algebra.tex labels lemma-local-criterion-flatness, lines23582--23631, andlemma-local-flat-ff, lines9184--9192; more-algebra.tex weak-regular Koszul exactness, Tag062F.
- M. Hovey and N. P. Strickland, Morava K-theories and localisation, Memoirs of the AMS 139, no. 666, 1999 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/kn-private.pdf), Section1 coefficient construction; the complete regular Honda coefficient rings are used, not an arbitrary faithfully-flat claim about the uncompleted Johnson--Wilson polynomial ring.
