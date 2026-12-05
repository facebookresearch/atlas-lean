# Bounded-weight residue continuity holds for every coefficient module

Fix a prime $p$ and positive height $h$ in the Honda Morava $E$-theory setting. Let $A=E_*$, let $\mathfrak a$ be the extension of the maximal ideal of $E_0$, and put $\kappa_*=A/\mathfrak a$. For each integer $n\ge0$, let $k=k(n)\ge1$ be a bound satisfying rank-one residue continuity for weights through $n$ and all homogeneous shifts. For every graded $A$-module $N$ and $0\le b\le n$, the quotient induces an isomorphism $\kappa_*\otimes_A T_b(N)\to\kappa_*\otimes_A T_b((A/\mathfrak a^k)\otimes_A N)$.

## Proof sketch

For a finite free N expand T_m(N) by the exponential comparison over every tuple of weights summing to m and apply the rank-one bound to each factor. For arbitrary free modules pass to the filtered union of finite homogeneous free summands. Finally express any graded module as a reflexive coequalizer of free modules. Both T_m and the residue tensor functors preserve that coequalizer, so the comparison remains an isomorphism. The nonlinear functor is used only with its proved sifted-colimit and exponential properties.

## Depends on

- [morava weight approximation functor](../algebraic-approximation/morava-weight-approximation-functor.md)
- [graded module over commutative base](../../../../../../Algebra/modules/graded-module-constructions/graded-module-over-commutative-base.md)

- [Bounded weights on rank-one modules have finite residue continuity](bounded-rank-one-residue-continuity.md)

## Proof depends on

- [A reflexive coequalizer presentation by free graded modules](graded-module-reflexive-free-presentation.md)
- [weight approximation sifted colimits](../algebraic-approximation/weight-approximation-sifted-colimits.md)
- [approximation exponential comparison](../algebraic-approximation/approximation-exponential-comparison.md)

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, Algebraic & Geometric Topology 15 (2015), 2065–2131, DOI 10.2140/agt.2015.15.2065. — [checked edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Corollary 4.2 and proof, pp. 2085–2086.
