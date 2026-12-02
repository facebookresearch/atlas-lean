# West-first routing is deadlock free

In a two-dimensional mesh, forbidding the two turns into the west direction leaves a partially adaptive routing in which the channels can be numbered so that packets only ever move to lower-numbered channels; hence packets can never wait for each other in a cycle.

**Mesh, channels and turns.** Take a two-dimensional mesh with $m$ nodes along the west–east axis and $k$ nodes along the south–north axis, with a channel from each node to each of its neighbours. A packet travelling west, east, south or north makes a 90-degree turn when it continues in a perpendicular direction; there are eight such turns.

**West-first routing.** West-first routing prohibits the two turns into the west direction (from north to west and from south to west). A packet therefore travels first west, if it has to, and then adaptively south, east and north. In the nonminimal version a packet may also make 180-degree turns; the minimal version uses only channels that lead toward the destination.

**Deadlock as circular wait.** In wormhole routing a packet holds the channels it occupies while its head waits for a next channel, and other packets cannot acquire the held channels. A *deadlock* is a circular wait: packets $P_1, \dots, P_q$ ($q \ge 1$) such that the head of each $P_i$ waits for a channel that the routing permits it to use next and that is held by $P_{i+1}$ (indices modulo $q$).

**Theorem (Glass–Ni).** On every $m \times k$ mesh:

1. the channels can be given two-digit numbers in base $\max(3m-2,\ k-1)$ so that, for every channel along which a packet can arrive at a node, every channel along which west-first routing can send it on (including a 180-degree turn of the nonminimal version) has a strictly smaller number;
2. consequently no circular wait can occur: west-first routing is deadlock free.

**Turn counts.** Glass and Ni count $4n(n-1)$ ninety-degree turns in an $n$-dimensional mesh, forming $n(n-1)$ abstract cycles of four turns, two in each of the $n(n-1)/2$ planes, and state (their Theorem 1) that at least one turn of each abstract cycle, a quarter of all turns, must be prohibited to prevent deadlock. West-first routing prohibits exactly two of the eight turns of a two-dimensional mesh, one from each abstract cycle. Of the 16 ways of prohibiting one turn per cycle in two dimensions they report that 12 prevent deadlock and 3 are distinct up to symmetry; they develop west-first, north-last and negative-first routing.

*Boundaries.* Deadlock here is the circular-wait notion above for this adaptive routing; the Dally–Seitz theorem, which is stated for deterministic routing functions, is not used. The numbering concerns meshes; tori, with wraparound channels, need additional measures. Freedom from livelock, and the latency and throughput comparisons of the source, which come from simulation, are separate matters.

## Depends on

None.

## Proof depends on

None.

## Expansion

Clause 1 (the proof of Glass and Ni's Theorem 2): give each westward channel a lower number the farther west it is, and give eastward, northward and southward channels still lower numbers, decreasing the farther east they are, using two digits in base $\max(3m-2, k-1)$ as in the source's Figures 6 and 7. Checking the four kinds of channel along which a packet can enter an arbitrary node (Figure 8 of the source) shows that every channel west-first may use to leave the node has a lower number than the entering channel; the 180-degree turn of the nonminimal version is one of the checked cases.

Clause 2: by clause 1, the channels a packet holds have strictly decreasing numbers from its tail to its head, so its head channel is the lowest-numbered channel it holds, and the channel it waits for is numbered lower still. In a circular wait $P_1, \dots, P_q$, choose $P_i$ whose head channel has the least number. It waits for a channel held by $P_{i+1}$, numbered below $P_i$'s head channel; but every channel $P_{i+1}$ holds is numbered at least as high as $P_{i+1}$'s head channel, and hence at least as high as $P_i$'s head channel. This contradiction shows that no circular wait exists.

## Sources

- C. J. Glass and L. M. Ni, "The turn model for adaptive routing", *Proceedings of the 19th Annual International Symposium on Computer Architecture (ISCA 1992)*, ACM, 1992, pp. 278–287, doi:[10.1145/139669.140384](https://doi.org/10.1145/139669.140384); open copy on a Cornell University course page: <https://web.csl.cornell.edu/courses/ece5750/glass.isca92.pdf>. Section 1 (deadlock as a packet waiting for an event that cannot happen; in wormhole routing a circular wait causes deadlock because packets hold resources while waiting, pp. 278–279), Section 2 (the turn model: $4n(n-1)$ turns and $n(n-1)$ abstract cycles; breaking all cycles prevents circular waits and allows the channels to be numbered so that every packet is routed along strictly decreasing numbers; Theorem 1, pp. 279–281), Section 3 (16 ways, 12 deadlock free, 3 unique up to symmetry, p. 281) and Section 3.1 (west-first algorithm, Theorem 2 and its proof by a two-digit channel numbering in base $\max(3m-2, n-1)$ for the source's $m \times n$ mesh, Figures 5–8, p. 281); Sections 3.2–3.3 (north-last and negative-first).
