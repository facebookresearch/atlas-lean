# Holomorphy and parameter regularity of phase trace brackets

The controlled local phase brackets are holomorphic in z near z_n and continuous in t on [0,1], including their continuation at z_n. If their coefficient families are C1 on the smooth core and the differentiated words obey the stated trace profiles, the brackets are C1 in t and their derivative is obtained by coefficient differentiation and $\partial_tR_t=R_t\dot\Delta_tR_t$. In particular the evaluated C_n words are C1; the dot-Dirac insertion Phi_n words are continuous, which suffices for their scalar integral.

## Proof sketch

Uniform trace bounds and logarithmic contour bounds give differentiation under the integral. Insert finite spectral cutoffs throughout the products. At z_n=−m the unweighted contour is an integral of a polynomial lambda^m times finite matrix resolvents, with more than m+1 resolvents, so it is zero by Cauchy's theorem at infinity. Trace-norm cutoff convergence transfers the zero to the original integral, uniformly in t and, for the C1 word classes, for the derivative. Simple-gamma cancellation then gives the continuation and its C1 parameter derivative. Parameter continuity on finite windows and the uniform trace tails justify the endpoint even though the unweighted endpoint resolvent is not norm-continuous on H.

## Depends on

- [The locally evaluated phase resolvent bracket](local-phase-resolvent-bracket.md)

## Proof depends on

- [Differentiation of phase resolvents on fixed levels](phase-resolvent-parameter-derivative.md)
- [Uniform trace bounds for even phase words](uniform-even-phase-trace-words.md)
- [Trace-norm convergence of internal spectral cutoffs](spectral-cutoff-product-trace-convergence.md)
- [Cancellation of a simple Euler-gamma pole](gamma-pole-cancellation.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Proposition4.14 and Remark7.2 gamma-zero argument, pp.95–99,110; differentiation in Lemma7.10, pp.114–115; the uniform cutoff argument is explicit.
