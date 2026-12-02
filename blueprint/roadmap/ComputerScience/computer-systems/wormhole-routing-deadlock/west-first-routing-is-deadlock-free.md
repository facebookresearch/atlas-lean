# West-first routing is deadlock free

In a two-dimensional mesh, forbidding the two turns into the west direction breaks both abstract turn cycles, and the resulting partially adaptive west-first routing is deadlock free; in an $n$-dimensional mesh at least a quarter of the 90-degree turns must be forbidden.

**Turns.** In an $n$-dimensional mesh each node has up to $2n$ directions of travel, and from each direction there are $2n - 2$ possible 90-degree turns, $4n(n-1)$ turns in all. They form two abstract cycles of four turns in each of the $n(n-1)/2$ planes, $n(n-1)$ abstract cycles in all. In a 2D mesh ($n = 2$) with directions west, east, south and north there are eight 90-degree turns in two abstract cycles (the clockwise and the counterclockwise one).

**West-first routing.** On a 2D mesh with $m$ nodes along the west–east axis and $k$ along the south–north axis, west-first routing prohibits the two turns into the west direction (from north to west and from south to west). A packet therefore travels first west, if it needs to, and then adaptively south, east and north; minimal and nonminimal variants exist, the nonminimal one also allowing a 180-degree turn.

**Theorem (Glass–Ni).**

1. In an $n$-dimensional mesh, any wormhole routing that allows every turn of some abstract cycle can form that cycle; so preventing deadlock this way requires prohibiting at least one turn from each abstract cycle, that is at least $n(n-1)$ turns, a quarter of all 90-degree turns.
2. West-first routing on a 2D mesh is deadlock free: the channels can be numbered so that every packet is routed along channels with strictly decreasing numbers.
3. Of the 16 ways of prohibiting one turn from each of the two abstract cycles of a 2D mesh, 12 prevent deadlock and 3 of those are distinct up to symmetry; the source develops west-first, north-last and negative-first routing. Figure 4 of the source shows why a badly chosen pair fails: there the three allowed left turns of one cycle together act as its prohibited right turn, and vice versa, so both cycles can still form.

So in 2D the minimum number of prohibited turns is exactly two, attained by west-first routing.

*Boundaries.* Clause 2 uses the channel-numbering criterion: if every channel a packet may request next has a lower number than the one it occupies, no cycle of waiting packets can form. For deterministic routing this is the sufficiency half of the Dally–Seitz theorem; for the adaptive west-first routing it is the same ordering argument applied to all permitted next channels. The turn model counts 90-degree turns in meshes; tori with wraparound channels need additional measures. The source's comparisons of latency and throughput are simulation results.

## Depends on

None.

## Proof depends on

- [Dally–Seitz deadlock-freedom theorem](dally-seitz-deadlock-freedom-theorem.md)

## Expansion

Clause 1: the $4n(n-1)$ turns partition into $n(n-1)$ abstract cycles of four turns each (two per plane). If all four turns of one cycle are allowed, packets can occupy channels around a square in that plane, each waiting for the next, so at least one turn per cycle must be prohibited; this gives the lower bound $n(n-1) = \tfrac14 \cdot 4n(n-1)$.

Clause 2: assign each channel of the $m \times k$ mesh a two-digit number in base $r = \max(3m-2, k-1)$: westward channels get lower numbers the farther west they are, and eastward, northward and southward channels still lower numbers the farther east they are. Checking the four kinds of input channel at an arbitrary node shows that every output channel west-first may choose has a lower number than the input channel. Hence a packet only ever requests a channel numbered lower than the channel its head occupies, and the head channel is the lowest-numbered channel the packet holds. In any set of packets each waiting for a channel held by another, take the packet whose head channel has the least number: it waits for a channel numbered lower still, held by some packet of the set, whose head channel is then numbered at most that low, a contradiction; so no cyclic wait exists.

## Sources

- C. J. Glass and L. M. Ni, "The turn model for adaptive routing", *Proceedings of the 19th Annual International Symposium on Computer Architecture (ISCA 1992)*, ACM, 1992, pp. 278–287, doi:[10.1145/139669.140384](https://doi.org/10.1145/139669.140384), Section 2 (the turn model; $4n(n-1)$ turns, $n(n-1)$ abstract cycles; Theorem 1 with its proof that at least one turn per abstract cycle must be prohibited), Section 3 (16 ways in 2D, 12 deadlock free, 3 unique up to symmetry; Section 3.1, west-first algorithm, Theorem 2 and its proof by a two-digit channel numbering in base $\max(3m-2, k-1)$ for an $m \times k$ mesh (the source's $m \times n$); Theorem 3 for north-last).
- W. J. Dally and C. L. Seitz, "Deadlock-free message routing in multiprocessor interconnection networks", *IEEE Transactions on Computers* C-36(5) (May 1987), 547–553, doi:[10.1109/TC.1987.1676939](https://doi.org/10.1109/TC.1987.1676939), Section II, Theorem 1 (the ordering argument the turn-model proof invokes).
