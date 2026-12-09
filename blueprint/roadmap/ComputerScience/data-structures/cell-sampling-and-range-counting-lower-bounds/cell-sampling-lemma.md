# Cell-sampling lemma

Let a static cell-probe structure with `$S$` cells of `$w$` bits, `$S \le 2^w$`, answer every query in a finite, possibly empty query type `$\mathcal Q$` with at most `$t$` read or write probe occurrences, including repeats, and fix an actual input `$d$`. The query programs may use adaptive reads and writes. Let `$C$` be a uniformly random set of exactly `$\Delta$` cell addresses, `$2t \le \Delta \le S$`. For every fixed query `$q$`, the probability that all distinct cell addresses probed by `$q$` (on the actual input) lie in `$C$` is at least `$\left(\frac{\Delta - t}{S}\right)^{t} \ge \left(\frac{\Delta}{2S}\right)^{t}$`. This probability is the number of `$\Delta$`-address sets containing those addresses divided by the total number of `$\Delta$`-address sets. Hence some set of `$\Delta$` cells resolves at least `$|\mathcal{Q}| \left(\frac{\Delta}{2S}\right)^{t}$` queries: their answers are determined by the addresses and contents of the cells in `$C$`. Here a resolved query has all its actual execution addresses in `$C$`, and running its program on any initial memory agreeing with the preprocessed memory for `$d$` at every address in `$C$` returns `$f(d,q)$`. All ratios and cardinality bounds use real arithmetic, with division by zero equal to zero and zeroth powers equal to one; empty memory (`$S=\Delta=t=0$`), zero probes, and zero-width words are allowed.

## Expansion

Statement prerequisites:

- [Static cell-probe structure with space $S$ and query time $t$](static-cell-probe-structure.md)

## Sources

- Rina Panigrahy, Kunal Talwar, Udi Wieder, "Lower Bounds on Near Neighbor Search via Metric Expansion", FOCS (2010), arXiv:1005.0418.
- Kasper Green Larsen, "Higher Cell Probe Lower Bounds for Evaluating Polynomials", FOCS (2012).
