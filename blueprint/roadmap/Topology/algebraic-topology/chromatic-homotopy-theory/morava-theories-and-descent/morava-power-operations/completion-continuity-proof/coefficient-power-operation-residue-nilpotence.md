# Power operations on maximal-ideal scalars are nilpotent modulo m

In the fixed Honda context, let m≥1, ν∈the degree-zero maximal ideal m0=(p,u1,...,u_(h−1)) of E0, and F a finite free graded E*-module. There is r=r(ν,m,F)≥1 such that the endomorphism T_m(ν:F→F)^r is zero modulo the maximal ideal. The exponent may depend on F; no uniformity over all finite ranks is asserted.

## Proof sketch

Realize F by a finite free E-module and form its ν-telescope. Both its coefficients and T_m of those coefficients are flat, since T_m preserves filtered colimits and finite freeness. The existing flat completed approximation identifies L0T_m of the telescope coefficients with π_*LK P_m of the telescope. By coefficient inversion this target has ν invertible, so reducing modulo m gives zero. Residue quotient comparison allows L0 to be removed after reduction. The telescope of the finite residue module T_m(F)/m is consequently zero; finite-module telescope nilpotence gives the exponent. T_m is nonlinear in maps, so T_m(ν) is retained as an endomorphism rather than replaced by ν^m.

## Depends on

- [morava weight approximation functor](../algebraic-approximation/morava-weight-approximation-functor.md)
- [finite free morava e module](../e-modules-and-completion/finite-free-morava-e-module.md)

## Proof depends on

- [inverted coefficient extended powers](inverted-coefficient-extended-powers.md)
- [finite module zero telescope nilpotence](finite-module-zero-telescope-nilpotence.md)
- [completion residue quotient comparison](completion-residue-quotient-comparison.md)
- [weight approximation sifted colimits](../algebraic-approximation/weight-approximation-sifted-colimits.md)
- [algebraic approximation preserves flatness](../algebraic-approximation/algebraic-approximation-preserves-flatness.md)
- [flat completed approximation isomorphism](../algebraic-approximation/flat-completed-approximation-isomorphism.md)
- [localized extended powers finite free](../localized-extended-powers/localized-extended-powers-finite-free.md)

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, Algebraic & Geometric Topology 15 (2015), 2065–2131, DOI 10.2140/agt.2015.15.2065. — [checked edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Corollary 4.5 and proof, p.2088; Remark4.6 explicitly records dependence on F.
