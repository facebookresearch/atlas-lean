# Regular single-parameter auction model

There are $n \ge 1$ bidders. Bidder $i$'s private value and report lie in a bounded interval
$[a_i,b_i]$ with $0 \le a_i < b_i$. The values are independent. On this interval the density
$f_i$ is continuous, strictly positive and integrates to one. Let $\phi_i$ be the
[virtual valuation](virtual-value.md) of the distribution $F_i$. The model is **regular**
when each $\phi_i$ is nondecreasing on its interval; flat portions are allowed.

The feasible allocations form a fixed set $X \subseteq \mathbb{R}_{\ge 0}^n$ containing the
zero vector. At each report profile $s$, a direct mechanism chooses an allocation $x(s) \in X$
and payments $p(s) \in \mathbb{R}^n$ to the seller. The rules are measurable, and payments
are integrable under the product law. Revenue is $\mathbb{E}[\sum_i p_i(v)]$ at truthful
reports $v$. Bidder $i$'s utility is $v_i x_i(s)-p_i(s)$. For every bidder, value and fixed
profile of opponents' reports, **dominant-strategy incentive compatibility** (DSIC) means that
truthful reporting maximizes this utility, and **individual rationality** (IR) means that
the truthful utility is nonnegative.

For a rule choosing a maximizer of $\sum_i \phi_i(s_i)y_i$ over $y\in X$, the **tie condition**
is that, with opponents' reports fixed, raising $s_i$ without changing $\phi_i(s_i)$ must not
decrease $x_i(s)$. In particular, a fixed choice for each vector of virtual values meets this
condition.

## Depends on

- [Single-parameter quasilinear mechanisms: model, DSIC and IR](../myerson-s-lemma-and-revenue-equivalence/remaining-clauses-of-single-parameter-quasilinear-mechanisms.md)
- [Value law](value-law.md)
- [Virtual valuation](virtual-value.md)

## Proof depends on

None.

## Sources

- Source: [Roger B. Myerson, *Optimal Auction Design*, Mathematics of Operations Research 6 (1981) (§5)][myerson1981optimal] (not read; unverified)
- Source: [Tim Roughgarden, *Revenue-Maximizing Auctions*, Stanford University, CS364A Lecture 5 (2013) (§3.1, Definition 3.1 and its nondecreasing relaxation)][roughgarden2013revenue] (not read; unverified)

[myerson1981optimal]: https://doi.org/10.1287/moor.6.1.58
[roughgarden2013revenue]: http://theory.stanford.edu/~tim/f13/l/l5.pdf
