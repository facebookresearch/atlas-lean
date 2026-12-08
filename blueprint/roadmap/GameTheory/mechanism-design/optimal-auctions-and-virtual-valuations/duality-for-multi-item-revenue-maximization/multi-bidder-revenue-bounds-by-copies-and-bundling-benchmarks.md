# Multi-bidder revenue bounds by copies and bundling benchmarks

In [an independent multi-item auction](independent-multi-item-auctions-and-simple-benchmarks.md) with any number of buyers:

1. if all buyers are unit-demand, $\mathrm{REV} \le 4\,\mathrm{OPT}^{\mathrm{COPIES}}$;
2. if all buyers are additive, $\mathrm{REV} \le 6\,\mathrm{OPT}^{\mathrm{COPIES}} + 2\,\mathrm{BVCG}$.

## Proof sketch

Averaging the per-profile canonical flows over the other buyers' types gives one flow per buyer, and [the duality bound](../multi-item-revenue-maximization/duality-virtual-welfare-revenue-bound.md) splits revenue into non-favorite, under-price and single-item terms, the first further into over-price and surplus terms. Each is bounded by the copies revenue (for surplus, by the revenue of VCG in the copies setting) and, for additive buyers, the core of the remaining term by twice the VCG-with-entry-fees revenue.

## Depends on

- [Independent multi-item auctions and simple benchmarks](independent-multi-item-auctions-and-simple-benchmarks.md)

## Proof depends on

- [Lagrangian duality upper bounds revenue by virtual welfare under flows](../multi-item-revenue-maximization/duality-virtual-welfare-revenue-bound.md)

## Sources

- Yang Cai, Nikhil R. Devanur and S. Matthew Weinberg, "A Duality Based Unified Approach to Bayesian Mechanism Design", Proceedings of the 48th Annual ACM Symposium on Theory of Computing (STOC 2016), 926–939, doi:10.1145/2897518.2897645, Section 6, Theorems 6–7, and Section 7, Lemmas 10–15 with the proofs of Theorems 6 and 7 (pp. 934–938).
