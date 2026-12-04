# A residue basis detects pro-free complete modules

Let P be L0-complete over the stated complete regular Noetherian local R. If Tor1^R(R/m,P)=0, any residue-field basis of P/mP and chosen lifts give an isomorphism L0(⊕_I R)→P. Conversely a pro-free P has Tor_s^R(R/m,P)=0 for all s>0 and is projective in the abelian category of L0-complete modules.

## Proof sketch

Lift a basis to a map F=⊕_I R→P and reflect it to f:L0F→P. Modulo m it is an isomorphism by the quotient comparison. The cokernel is complete and has zero residue, so derived Nakayama makes f surjective. The exact Tor sequence and Tor1(R/m,P)=0 show that the complete kernel has zero residue and is zero. For the converse, Hovey–Strickland describes completed free modules as coefficient families tending m-adically to zero and checks a regular parameter sequence coefficientwise; the successive quotient Tor sequences give all higher Tor vanishing. Reflection of a free module is projective because maps into complete targets are maps from the free module.

## Depends on

- [pro free complete module](pro-free-complete-module.md)
- [l zero complete module reflection](../module-completion-and-freeness/l-zero-complete-module-reflection.md)

## Proof depends on

- [completion residue quotient comparison](completion-residue-quotient-comparison.md)
- [derived completion nakayama](derived-completion-nakayama.md)

## Expansion

The actual algebraic Tor exact sequence and complete kernel/cokernel construction. Retain the source-exact Tor input and the unrestricted residue basis; no finite-basis surrogate for arbitrary P.

## Sources

- Mark Hovey and Neil Strickland, Morava K-theories and localisation, Memoirs of the American Mathematical Society 139, no.666 (1999). — [checked edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/kn-private.pdf), Theorem A.9, pp.89–90, (4)⇒(5), (5)⇒(1)⇒(3), and (5)⇒(6).
- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, Algebraic & Geometric Topology 15 (2015), 2065–2131, DOI 10.2140/agt.2015.15.2065. — [checked edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Proposition A.15, p.2122, projective/pro-free equivalence.
