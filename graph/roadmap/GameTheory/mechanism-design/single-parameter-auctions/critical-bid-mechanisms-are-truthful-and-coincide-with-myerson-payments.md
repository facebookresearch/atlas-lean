# Critical-bid mechanisms are truthful and coincide with Myerson payments

Let a deterministic binary allocation rule be monotone in each bidder’s own nonnegative real bid with all other bids fixed. Charge each winner the infimum of its winning bids on that fixed slice and each loser zero. For every bidder $i$, every profile $b_{-i}\ge0$ of opponents’ reports, and every true value $v\ge0$ and report $z\ge0$,
$v x_i(z,b_{-i})-p_i(z,b_{-i})\le v x_i(v,b_{-i})-p_i(v,b_{-i})$.
Truthful utility is nonnegative, and $p_i(0,b_{-i})=0$ even if a zero bid receives service.

Writing $x(t)=x_i(t,b_{-i})$, the payment on any report $z\ge0$ is also the normalized Myerson payment $z x(z)-\int_0^z x(t)\,dt$. Conversely, binary service specified by an empty winning set or by a threshold with either endpoint convention is nondecreasing on the bid domain.

## Proof sketch

If no bid wins, service, payment and utility all vanish. Otherwise let $c$ be the cutoff. Winning gives utility $v-c$ and losing gives zero, independently of which bid produces the outcome. For $v>c$ the first outcome is better, for $v<c$ the second is better, and at $v=c$ both give zero. This proves the incentive and participation inequalities without choosing a tie rule.

The step function $x$ is one above $c$ and zero below it. The endpoint does not affect the integral, but **does** affect the term $z x(z)$: at $z=c$ the formula charges $c$ if served and zero otherwise. A zero bid either loses or wins at cutoff zero.

## Depends on

- [Critical bid of a binary monotone allocation rule](critical-bid-of-a-binary-monotone-allocation-rule.md)
- [Dominant-strategy incentive compatibility of a single-parameter auction](../myerson-s-lemma-and-revenue-equivalence/dsic.md)
- [Myerson payment of an allocation rule](../myerson-s-lemma-and-revenue-equivalence/myerson-payment.md)

## Sources

- T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford, Fall 2013, Lecture 3, Theorem 4.3, and Lecture 4, §1.3.
- R. B. Myerson, “Optimal Auction Design”, *Mathematics of Operations Research* 6(1), 1981, Lemma 2 (payment identity with the lowest-type utility normalized to zero).
