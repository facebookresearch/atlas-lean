# The residue criterion for vanishing derived completion

Let $(R,\mathfrak m)$ be a complete regular Noetherian local ring. For every $R$-module $N$, one has $L_0N=0$ if and only if $N/\mathfrak mN=0$. In particular an $L_0$-complete module with $N=\mathfrak mN$ is zero, without a finite-generation assumption.

## Proof sketch

The maps L0N→ordinary completion→N/mN are surjective. Conversely N=mN implies N=m^aN for all a. The finite quotients m^a/m^(a+1) are residue-field vector spaces, so the transition maps in Tor1(R/m^a,N) are surjective. The Tor/lim1 completion exact sequence then has zero ordinary-completion term and zero lim1 term, so L0N=0. For complete N use N≅L0N.

## Depends on

- [Regular local ring](../../../../../../RingTheory/local-rings/regular-local-rings/regular-local-ring.md)
- [Derived maximal-ideal completion of modules](../../../../../../RingTheory/local-rings/adic-completion/derived-completion-of-regular-local-modules.md)
- [The derived-complete module reflector over a regular local ring](../../../../../../RingTheory/local-rings/adic-completion/regular-local-derived-completion-reflector.md)

## Proof depends on

- [completion residue quotient comparison](completion-residue-quotient-comparison.md)

## Expansion

Separate the natural Tor–inverse-limit sequence for derived completion from the Tor exact sequences of $0\to\mathfrak m^a/\mathfrak m^{a+1}\to R/\mathfrak m^{a+1}\to R/\mathfrak m^a\to0$. When $N/\mathfrak mN=0$, these sequences give the surjective transition maps needed for vanishing of the derived inverse limit.

## Sources

- Mark Hovey and Neil Strickland, Morava K-theories and localisation, Memoirs of the American Mathematical Society 139, no. 666 (1999). — [checked edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/kn-private.pdf), Theorem A.6(c),(d), pp. 86–87, including the Tor transition/lim1 proof.
- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, Algebraic & Geometric Topology 15 (2015), 2065–2131, DOI 10.2140/agt.2015.15.2065. — [checked edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Proposition A.6(3), p. 2119.
