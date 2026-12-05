# Bounded weights on rank-one modules have finite residue continuity

Fix p prime and h>0 in the Honda Morava context, and write A=E*, a=m0 A and κ*=A/a. For every integer n≥0 there is k(n)≥1 such that for all weights 0≤b≤n and q∈Z, the quotient-induced map κ*⊗_A T_b(Σ^q A)→κ*⊗_A T_b(Σ^q(A/a^k)) is an isomorphism. The same holds for every k′≥k(n). All tensor products and maps are graded, and a is the maximal ideal extended from E0.

## Proof sketch

For n=0 take k(0)=1: the only weight is zero, T_0 is constant with value A, and the quotient-induced map is the identity. Now assume n≥1. For fixed parity q choose scalar nilpotence exponents for each parameter u_i and weights 1,...,n on the rank-one input. Sum the maxima over weights to obtain k. Every generator of the kth ideal power has a scalar factor whose positive-weight operation is zero modulo the maximal ideal. Apply T_m to the explicit reflexive presentation of the quotient. The exponential comparison splits the source into all weight tuples summing to m. After residue reduction, both arrows are the identity on the tuple with weight m in the distinguished first factor and zero on every other tuple. Their coequalizer is T_m(Σ^qE*) modulo m. Two-periodicity reduces q to its two parity representatives, and the larger of their bounds works for all q. For deeper quotients the factorization through the chosen quotient and surjectivity of T_m on regular epimorphisms give the claim.

## Depends on

- [morava weight approximation functor](../algebraic-approximation/morava-weight-approximation-functor.md)
- [periodic graded component shift](../../../../../../Algebra/modules/graded-module-constructions/periodic-graded-component-shift.md)

## Proof depends on

- [coefficient power operation residue nilpotence](coefficient-power-operation-residue-nilpotence.md)
- [ideal power monomial pigeonhole](ideal-power-monomial-pigeonhole.md)
- [ideal quotient reflexive free presentation](ideal-quotient-reflexive-free-presentation.md)
- [positive weight power of zero](positive-weight-power-of-zero.md)
- [weight approximation sifted colimits](../algebraic-approximation/weight-approximation-sifted-colimits.md)
- [approximation exponential comparison](../algebraic-approximation/approximation-exponential-comparison.md)

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, Algebraic & Geometric Topology 15 (2015), 2065–2131, DOI 10.2140/agt.2015.15.2065. — [checked edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Proposition 4.1, statement p. 2085 and proof pp. 2088–2090; the shift-uniform bound is the maximum of the two parity bounds.
