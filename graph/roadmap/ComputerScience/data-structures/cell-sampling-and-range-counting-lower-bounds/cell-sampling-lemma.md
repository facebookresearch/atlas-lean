# Cell-sampling lemma

Let $f(d,q)$ be the required answer to query $q$ on input $d$. Consider a static cell-probe structure with $S$ cells of $w$ bits, where $S\le 2^w$, and a finite, possibly empty query set $\mathcal Q$. On each input it answers every query using at most $t$ read or write probes, counting repeats. Fix an input $d$ and sample a set $C$ uniformly from all sets of exactly $\Delta$ addresses, where $2t\le\Delta\le S$.

A query is captured if every distinct address read or written during its execution on the preprocessed memory for $d$ belongs to $C$. For each fixed query the capture probability is the fraction of the $\Delta$-address sets containing all those addresses. It is at least $((\Delta-t)/S)^t$, which is at least $(\Delta/(2S))^t$.

Some such set $C$ captures at least $|\mathcal Q|(\Delta/(2S))^t$ queries. Each captured query $q$ returns $f(d,q)$ on every initial memory agreeing with the preprocessed memory on $C$, even when the program uses adaptive reads and writes. The bounds use real arithmetic, with division by zero equal to zero and zeroth powers equal to one. Empty memory ($S=\Delta=t=0$), zero probes and zero-width words are allowed.

## Sources

- Rina Panigrahy, Kunal Talwar, Udi Wieder, "Lower Bounds on Near Neighbor Search via Metric Expansion", FOCS (2010), arXiv:1005.0418.
- Kasper Green Larsen, "Higher Cell Probe Lower Bounds for Evaluating Polynomials", FOCS (2012).
