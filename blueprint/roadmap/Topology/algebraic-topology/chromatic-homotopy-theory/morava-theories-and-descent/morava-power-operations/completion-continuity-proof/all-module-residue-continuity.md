# Bounded-weight residue continuity holds for every coefficient module

In the same context A=E*, a=m0 A and κ*=A/a, let k(n) be the rank-one bound. For every graded A-module N and weight 0≤b≤n, the natural map κ*⊗_A T_b(N)→κ*⊗_A T_b((A/a^k)⊗_A N) is an isomorphism. No flatness or finite-generation hypothesis on N is required.

## Proof sketch

For a finite free N expand T_m(N) by the exponential comparison over every tuple of weights summing to m and apply the rank-one bound to each factor. For arbitrary free modules pass to the filtered union of finite homogeneous free summands. Finally express any graded module as a reflexive coequalizer of free modules. Both T_m and the residue tensor functors preserve that coequalizer, so the comparison remains an isomorphism. The nonlinear functor is used only with its proved sifted-colimit and exponential properties.

## Depends on

- [morava weight approximation functor](../algebraic-approximation/morava-weight-approximation-functor.md)
- [graded module over commutative base](../../../../../../Algebra/modules/graded-module-constructions/graded-module-over-commutative-base.md)

## Proof depends on

- [bounded rank one residue continuity](bounded-rank-one-residue-continuity.md)
- [ideal quotient reflexive free presentation](ideal-quotient-reflexive-free-presentation.md)
- [weight approximation sifted colimits](../algebraic-approximation/weight-approximation-sifted-colimits.md)
- [approximation exponential comparison](../algebraic-approximation/approximation-exponential-comparison.md)

- [Explicit reflexive graded free presentation](../../../../../../Algebra/modules/graded-module-constructions/graded-free-presentations/reflexive-free-coequalizer.md)

## Construction support

The explicit free evaluation on all homogeneous elements, its free cover of the degreewise kernel, and the common section of the two relation maps supply the required reflexive presentation. The linked construction retains all integer degrees and arbitrary generator sets. The rank-one, exponential and sifted-colimit proof inputs remain required.

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, Algebraic & Geometric Topology 15 (2015), 2065–2131, DOI 10.2140/agt.2015.15.2065. — [checked edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Corollary4.2 and proof, pp.2085–2086.
