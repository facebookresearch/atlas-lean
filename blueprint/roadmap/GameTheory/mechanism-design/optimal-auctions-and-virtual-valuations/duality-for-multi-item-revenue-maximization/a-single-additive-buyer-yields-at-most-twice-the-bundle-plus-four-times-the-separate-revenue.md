# A single additive buyer yields at most twice the bundle plus four times the separate revenue

For a single additive buyer in [an independent multi-item auction](independent-multi-item-auctions-and-simple-benchmarks.md),

$$
\mathrm{REV} \le 2\,\mathrm{BREV} + 4\,\mathrm{SREV}.
$$

## Proof sketch

Using the canonical flow in [the duality bound](../multi-item-revenue-maximization/duality-virtual-welfare-revenue-bound.md), revenue is at most the copies revenue plus the expected value of non-favorite items. With $r = \mathrm{SREV}$, split the latter into a tail, where an item's value exceeds $r$, bounded by $r$ via selling separately, and a core of values at most $r$, whose sum has variance small enough that the grand bundle priced at its mean minus $2r$ sells with probability at least $1/2$, giving $\mathrm{CORE} \le 2\,\mathrm{BREV} + 2\,\mathrm{SREV}$. For an additive buyer the copies revenue equals $\mathrm{SREV}$.

## Depends on

- [Independent multi-item auctions and simple benchmarks](independent-multi-item-auctions-and-simple-benchmarks.md)

## Proof depends on

- [Lagrangian duality upper bounds revenue by virtual welfare under flows](../multi-item-revenue-maximization/duality-virtual-welfare-revenue-bound.md)

## Sources

- Yang Cai, Nikhil R. Devanur and S. Matthew Weinberg, "A Duality Based Unified Approach to Bayesian Mechanism Design", Proceedings of the 48th Annual ACM Symposium on Theory of Computing (STOC 2016), 926–939, doi:10.1145/2897518.2897645, Section 5, Lemmas 5, 7–9 and Theorem 5 (pp. 933–934).
