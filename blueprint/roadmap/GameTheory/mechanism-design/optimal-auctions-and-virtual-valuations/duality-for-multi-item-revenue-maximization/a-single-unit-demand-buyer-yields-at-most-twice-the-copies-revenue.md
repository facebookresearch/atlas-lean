# A single unit-demand buyer yields at most twice the copies revenue

For a single unit-demand buyer in [an independent multi-item auction](independent-multi-item-auctions-and-simple-benchmarks.md), $\mathrm{REV} \le 2\,\mathrm{OPT}^{\mathrm{COPIES}}$.

## Proof sketch

A canonical flow partitions types by the item of largest surplus and routes flow only within each item's coordinate, so the virtual value of the favorite item is at most Myerson's ironed virtual value and of every other item its value. By [the duality bound](../multi-item-revenue-maximization/duality-virtual-welfare-revenue-bound.md) revenue splits into a term at most the copies revenue and a non-favorite term at most the revenue of VCG in the copies setting.

## Depends on

- [Independent multi-item auctions and simple benchmarks](independent-multi-item-auctions-and-simple-benchmarks.md)

## Proof depends on

- [Lagrangian duality upper bounds revenue by virtual welfare under flows](../multi-item-revenue-maximization/duality-virtual-welfare-revenue-bound.md)

## Sources

- Yang Cai, Nikhil R. Devanur and S. Matthew Weinberg, "A Duality Based Unified Approach to Bayesian Mechanism Design", Proceedings of the 48th Annual ACM Symposium on Theory of Computing (STOC 2016), 926–939, doi:10.1145/2897518.2897645, Section 5, Lemmas 5–6 and Theorem 4 (pp. 932–933).
