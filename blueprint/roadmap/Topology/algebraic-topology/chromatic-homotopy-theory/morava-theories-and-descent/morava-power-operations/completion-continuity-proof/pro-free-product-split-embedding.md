# A completed free module splits into a product of copies of R

Let $(R,\mathfrak m)$ be a complete regular Noetherian local ring. For a set $I$, the natural map $L_0(\bigoplus_I R)\to\prod_I R$ is a split monomorphism. More generally, a map between pro-free modules that is injective modulo $\mathfrak m$ is a split monomorphism.

## Proof sketch

For the displayed product set Q=∏_I R. The finite-presentation tensor/product comparison gives Q/m^aQ≅∏_I(R/m^a) for every a≥1, since R/m^a is finitely presented. Products commute with inverse limits and R is complete, so Q is m-adically complete and therefore L0-complete. The Noetherian flat-product theorem makes Q ordinarily flat, hence Tor1^R(R/m,Q)=0; the residue-basis criterion makes Q pro-free. For a general map between pro-free modules that is injective modulo m, extend a residue basis of the domain to a residue basis of the codomain. The corresponding completed free modules identify with the two pro-free objects by that criterion. The inclusion of their free bases splits, and reflection preserves the splitting. For the natural product map, residue quotient comparison identifies its reduction with the inclusion of the direct sum into the product of residue fields, so this split-monomorphism argument applies.

## Depends on

- [Regular local ring](../../../../../../RingTheory/local-rings/regular-local-rings/regular-local-ring.md)
- [Derived maximal-ideal completion of modules](../../../../../../RingTheory/local-rings/adic-completion/derived-completion-of-regular-local-modules.md)
- [pro free complete module](pro-free-complete-module.md)

## Proof depends on

- [pro free residue basis criterion](pro-free-residue-basis-criterion.md)
- [completion residue quotient comparison](completion-residue-quotient-comparison.md)
- [finite presentation tensor products](../../../../../../Algebra/modules/completion-proof-support/finite-presentation-tensor-products.md)
- [noetherian flat module products](../../../../../../Algebra/modules/completion-proof-support/noetherian-flat-module-products.md)

## Sources

- Mark Hovey and Neil Strickland, Morava K-theories and localisation, Memoirs of the American Mathematical Society 139, no. 666 (1999). — [checked edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/kn-private.pdf), Theorem A.6(a),(g), pp. 86–88, ordinary-completion and product closure; Proposition A.13 and proof, pp. 90–91; Corollary A.11, p. 90.
- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, Algebraic & Geometric Topology 15 (2015), 2065–2131, DOI 10.2140/agt.2015.15.2065. — [checked edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Proposition A.15 proof, p. 2122, retract-of-product argument.
