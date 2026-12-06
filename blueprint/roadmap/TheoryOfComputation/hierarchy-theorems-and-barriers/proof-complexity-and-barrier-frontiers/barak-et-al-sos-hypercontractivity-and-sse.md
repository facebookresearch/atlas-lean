# Sum-of-Squares hypercontractivity certification and Khot–Vishnoi refutation

A constant-degree (4-round) Sum-of-Squares relaxation certifies the $2 \to 4$ hypercontractive norm bound on the degree-$d$ Fourier projection operator, and 8 rounds of Sum-of-Squares refute the Khot–Vishnoi noisy-cube and short-code Unique Games integrality-gap instances.

## Statement

1. *Constant-degree SoS hypercontractivity* (Theorem 2.2): For every integer $d \ge 1$, the degree-$4$ Sum-of-Squares tensor relaxation certifies the $2 \to 4$ hypercontractivity bound $\|P_d f\|_4^4 \le 9^d \|P_d f\|_2^4$ for the degree-$d$ Fourier projection operator $P_d$ on $\{-1, 1\}^n$.
2. *Refuting Khot–Vishnoi Unique Games instances* (Theorem 2.6): Eight rounds of the Sum-of-Squares hierarchy certify value at most $1/100$ on the Khot–Vishnoi quotient noisy-cube and short-code Unique Games integrality-gap instances (which fool the basic SDP).

## Expansion

Factor the Barak–Brandão–Harrow–Kelner–Steurer–Zhou result into three components:

1. *Degree-$4$ SoS proof of $2 \to 4$ hypercontractivity*: prove the two-point inequality $(a^2 + 3 b^2)^2 - (a^4 + 6 a^2 b^2 + b^4) \ge 0$ as an explicit sum of squares and tensorize over $n$ coordinates to bound the degree-$4$ Tensor-SDP value of $P_d$ by $9^d$.
2. *SoS certification of small-set expansion from $2 \to 4$ bounds*: prove in constant-degree SoS that any graph whose top-eigenspace projector has a certified $2 \to 4$ norm bound cannot contain a non-expanding small set.
3. *Eight-round refutation of Khot–Vishnoi Unique Games instances*: apply the certified hypercontractivity of the noisy-cube and short-code eigenspaces to bound the 8-round SoS value of the Khot–Vishnoi Unique Games instances by at most $1/100$.

## Depends on

- [Sums-of-Squares proof system](../../../Logic/proof-theory/algebraic-and-semialgebraic-proof-systems/sums-of-squares-proof-system.md)
- [The small-set expansion hypothesis](../../pcp-and-inapproximability/sdp-optimality-and-approximation-resistance/small-set-expansion-hypothesis.md)
- [The Unique Games Conjecture](../../pcp-and-inapproximability/pcp-constructions/the-unique-games-conjecture.md)
- [Khot–Vishnoi integrality gaps for unique games and cut problems](../../pcp-and-inapproximability/sdp-optimality-and-approximation-resistance/khot-vishnoi-gap.md)

## Proof depends on

- [Sums-of-Squares proof system](../../../Logic/proof-theory/algebraic-and-semialgebraic-proof-systems/sums-of-squares-proof-system.md)
- [The small-set expansion hypothesis](../../pcp-and-inapproximability/sdp-optimality-and-approximation-resistance/small-set-expansion-hypothesis.md)
- [The Unique Games Conjecture](../../pcp-and-inapproximability/pcp-constructions/the-unique-games-conjecture.md)
- [Khot–Vishnoi integrality gaps for unique games and cut problems](../../pcp-and-inapproximability/sdp-optimality-and-approximation-resistance/khot-vishnoi-gap.md)

## Sources

- B. Barak, F. G. S. L. Brandão, A. W. Harrow, J. Kelner, D. Steurer, and Y. Zhou, "Hypercontractivity, sum-of-squares proofs, and their applications", *Proceedings of the 44th Annual ACM Symposium on Theory of Computing (STOC)*, pp. 307–326, 2012, Theorem 2.2 and Theorem 2.6, [https://doi.org/10.1145/2213977.2214006](https://doi.org/10.1145/2213977.2214006).
