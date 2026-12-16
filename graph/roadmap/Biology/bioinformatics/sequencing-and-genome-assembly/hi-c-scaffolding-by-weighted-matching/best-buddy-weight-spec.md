# Retained best-buddy edges form a matching and are computed in linear time

**Retained best-buddy edges form a matching and are computed in linear time** (Ghurye et al.
2019, Methods, "Scaffold graph construction"). Let the contig ends form a type `V`, with
`contig u : κ` the contig carrying the end `u`; let `N s(u, v)` be the number of Hi-C read pairs
with one read on each of the ends `u` and `v`, `C k` the number of cut sites on the contig `k`,
and `W x y = N s(x, y) / (C (contig x) + C (contig y))` the normalized Hi-C weight. Then:

1. a retained edge is the unique heaviest edge incident to both of its ends: if `u` and `v` lie
   on different contigs and `1 < bestBuddyWeight contig N C u v`, then `W x y < W u v` for every
   other edge `{x, y} ≠ {u, v}` between ends of different contigs that meets `{u, v}`;
2. hence the retained edges form a matching: two different retained edges `{u, v}` and `{x, y}`
   share no end;
3. if the largest and second-largest incident weights are stored at each node, all best-buddy
   weights are computed in `O(|E|)` time. Precisely, let `m₁ u` be the largest weight `W u y` of
   an edge at `u` (one to an end `y` of another contig), attained at an end `a`, and `m₂ u` the
   largest weight of the other edges at `u`, those to ends `y ≠ a`. For a list `E` of edges
   between ends of different contigs, evaluate for each `(u, v)` in `E`
   `W u v / max (if W u v = m₁ u then m₂ u else m₁ u) (if W u v = m₁ v then m₂ v else m₁ v)`,
   charging `4` operations for its two comparisons with stored maxima, its maximum and its
   division, and reading the weight and the stored values for free. In the cost monad `TimeM`,
   this returns the best-buddy weights of the edges of `E` with `4 * E.length` operations.
