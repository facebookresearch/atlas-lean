# A residue basis detects pro-free complete modules

Let $(R,\mathfrak m)$ be a complete regular Noetherian local ring. Let $P$ be $L_0$-complete. If $\operatorname{Tor}^R_1(R/\mathfrak m,P)=0$, any basis of $P/\mathfrak mP$ and a choice of lifts give an isomorphism $L_0(\bigoplus_I R)\to P$. Conversely, a pro-free $P$ has $\operatorname{Tor}^R_s(R/\mathfrak m,P)=0$ for all $s>0$ and is projective in the abelian category of $L_0$-complete modules.

## Proof sketch

Lift a basis to a map F=⊕_I R→P and reflect it to f:L0F→P. Modulo m it is an isomorphism by the quotient comparison. The cokernel is complete and has zero residue, so derived Nakayama makes f surjective. The exact Tor sequence and Tor1(R/m,P)=0 show that the complete kernel has zero residue and is zero. For the converse, Hovey–Strickland describes completed free modules as coefficient families tending m-adically to zero and checks a regular parameter sequence coefficientwise; the successive quotient Tor sequences give all higher Tor vanishing. Reflection of a free module is projective because maps into complete targets are maps from the free module.

## Depends on

- [Regular local ring](../../../../../../RingTheory/local-rings/regular-local-rings/regular-local-ring.md)
- [Derived maximal-ideal completion of modules](../../../../../../RingTheory/local-rings/adic-completion/derived-completion-of-regular-local-modules.md)
- [pro free complete module](pro-free-complete-module.md)
- [The derived-complete module reflector over a regular local ring](../../../../../../RingTheory/local-rings/adic-completion/regular-local-derived-completion-reflector.md)

## Proof depends on

- [completion residue quotient comparison](completion-residue-quotient-comparison.md)
- [derived completion nakayama](derived-completion-nakayama.md)

## Expansion

Separate the lifted-basis map furnished by the reflector, the exact Tor calculation on its complete kernel and cokernel, and the coefficientwise regularity of a parameter sequence on completed free modules with an arbitrary basis.

## Sources

- Mark Hovey and Neil Strickland, Morava K-theories and localisation, Memoirs of the American Mathematical Society 139, no. 666 (1999). — [checked edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/kn-private.pdf), Theorem A.9, pp. 89–90, (4)⇒(5), (5)⇒(1)⇒(3), and (5)⇒(6).
- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, Algebraic & Geometric Topology 15 (2015), 2065–2131, DOI 10.2140/agt.2015.15.2065. — [checked edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Proposition A.15, p. 2122, projective/pro-free equivalence.
