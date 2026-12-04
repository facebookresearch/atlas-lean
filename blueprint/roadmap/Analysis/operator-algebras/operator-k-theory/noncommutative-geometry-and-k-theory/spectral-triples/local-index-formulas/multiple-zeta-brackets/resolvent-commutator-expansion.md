# Expansion of differential commutators with a resolvent

For lambda outside SpecDelta, write R_lambda=(lambda−Delta)^−1 and nabla(X)=[Delta,X]. If X∈Dcal_q and h≥1 is an integer, the commutator [R_lambda^h,X] has expansion sum_(k≥1)(h(h+1)⋯(h+k−1)/k!)nabla^k(X)R_lambda^(h+k). After terms k=1,…,N its remainder has analytic order at most q−2h−N−1. Thus finite truncations give arbitrarily low-order remainders; the contour estimates used below are uniform along a fixed vertical line left of the spectrum.

## Proof sketch

Use [R,X]=R nabla(X)R and repeatedly commute the left resolvents to the right. Cauchy functional calculus for powers gives the binomial coefficients; each added commutator raises differential order by one while its added resolvent lowers analytic order by two. The explicit remainder integral controls its norm on the Hilbert scale, uniformly on the vertical contour.

## Depends on

- [A generalized differential algebra of order two](../differential-calculus/generalized-differential-algebra.md)
- [Analytic order on the smooth Hilbert scale](../differential-calculus/analytic-operator-order.md)

## Proof depends on

- [Self-adjointness of real measurable spectral integrals](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/unbounded-real-borel-calculus.md)
- [Differential operators act on the full nonnegative Hilbert scale](../differential-calculus/differential-sobolev-scale-estimate.md)
- [The bounded measurable spectral star representation](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/bounded-borel-functional-calculus.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Lemma4.20 and full Cauchy/remainder proof, pp.96–97.
