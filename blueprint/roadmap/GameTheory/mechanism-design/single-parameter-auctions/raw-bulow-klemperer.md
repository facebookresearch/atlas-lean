# One extra bidder bounds the mechanism's expected revenue

Let `ν` be a probability law
on `ℝ` with `ν (Iio 0) = 0`, whose raw revenue curve `q ↦ q * quantilePrice ν q` is concave on
`(0, 1]`. For any number `n` of bidders and any allocation and payment rules `(p, x)` satisfying
`IsRawAdmissible ν n`, the expected total payment under `n` independent draws from `ν` is at most
the expected `vickreyPrice` in the no-reserve second-price auction with `n + 1` independent draws
from the same law. This is an inequality of expectations, not of payments at every profile.
It permits equality and does not assume a density or a finite marginal mean.

## Sources

- J. Bulow and P. Klemperer, "Auctions versus negotiations", *American Economic Review* 86(1) (1996), 180–194, Section II; T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford University, Fall 2013, Lecture 6, Theorem 4.1. These are sources for the competition comparison; here the law assumption is raw quantile-curve concavity and the mechanism class has the nonnegative report and integrability conditions in `IsRawAdmissible`.
