# Products of flat modules over a Noetherian ring are flat

Let R be a commutative Noetherian ring and (N_i) any family of flat R-modules. Then ∏_iN_i is flat. Consequently a direct summand of ∏_iR is flat.

## Proof sketch

A finitely generated ideal J of Noetherian R is finitely presented. The finite-presentation tensor comparison identifies J⊗∏N_i with ∏(J⊗N_i). Its map to ∏N_i is a product of injective maps by flatness, hence injective. The ideal tensor criterion proves flatness; direct summands preserve injectivity after tensor.

## Depends on

- [module](../module.md)

## Proof depends on

- [Ideal criterion for flatness of a module over a commutative ring](../../../RingTheory/modules/flatness-ideal-criterion.md)
- [Ideals of a Noetherian ring are finitely presented modules](noetherian-ideals-finitely-presented.md)
- [finite presentation tensor products](finite-presentation-tensor-products.md)

## Sources

- The Stacks Project, Coherent rings. — [checked edition](https://stacks.math.columbia.edu/tag/05CZ), Proposition 10.90.6, (1)⇒(2), exact ideal-tensor proof. Noetherian rings are coherent; the source proves the stronger coherent-ring version.
- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, Algebraic & Geometric Topology 15 (2015), 2065–2131, DOI 10.2140/agt.2015.15.2065. — [checked edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Proposition A.15 proof, p. 2122, Noetherian flat-product input.
