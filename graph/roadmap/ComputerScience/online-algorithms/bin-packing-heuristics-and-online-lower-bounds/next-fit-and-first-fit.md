# Next Fit and First Fit

Fix a capacity $C \in \mathbb N$; item sizes are natural numbers, and zero sizes and $C = 0$ are allowed. A packing of a list of items is a list of bins, each a list of items, that together contain exactly the given items, counted with multiplicity, with every bin of total size at most $C$; empty bins are allowed. Both algorithms map the empty input to no bins and process items one at a time in input order, bins ordered by creation and the items of a bin by arrival. On a next item $a \le C$: **Next Fit** keeps a single open bin, the last one, and $a$ joins it if its total plus $a$ is at most $C$; otherwise (also when there is no bin yet) that bin is closed and a new last bin $[a]$ is opened. **First Fit** keeps all bins open: $a$ joins the first bin whose total plus $a$ is at most $C$, and if there is none a new last bin $[a]$ is opened. Both return packings whenever every item is at most $C$.

## Sources

- D. S. Johnson, "Near-Optimal Bin Packing Algorithms", PhD thesis, Massachusetts Institute of Technology, 1973.
- D. P. Williamson and D. B. Shmoys, "The Design of Approximation Algorithms", Cambridge University Press, 2011.
