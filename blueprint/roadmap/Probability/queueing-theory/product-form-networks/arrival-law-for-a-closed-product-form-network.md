# The arrival theorem for closed product-form networks

Consider a closed Jackson network of single-server first-come, first-served exponential stations with $K\ge1$ customers in the Gordon–Newell stationary regime. Suppose the stream of moves from a fixed station $i$ to other stations has positive stationary intensity. At a typical move in that stream, remove the moving customer from the pre-move queue-length vector. The remaining vector has the stationary product form of the same network with $K-1$ customers, using the same positive traffic vector. The same holds when the moves are restricted to a particular destination $j\ne i$, provided the selected stream has positive intensity. It also holds for moves arriving from other stations at a specified destination with positive incoming intensity. At $K=1$ all the remaining station counts are zero.

The remainder just after routing is the same as just before the move: exclude the moving customer from its destination rather than its source. Thus the customer sees the rest of the network in equilibrium as if it were not there. This is an analogy with Poisson arrivals seeing time averages, not a claim that the move clock is an external Poisson clock.

For arrival epochs at a station, the reduced-population law is the closed single-class case of Le Boudec's arrival theorem (Theorem 8.16). The proof below treats the interstation moves of the queue-length chain.

## Depends on

- [Stationary product form for a closed queueing network](stationary-product-form-for-a-closed-queueing-network.md): the stationary law for a fixed population.
- [Departure-epoch state law in a closed network](departure-event-state-law-in-a-closed-network.md): event-intensity sampling at selected moves.
- [Product-form departure weights in a closed network](closed-product-form-departure-weights.md): the remainder-state intensities and their normalization.

## Proof

In the notation of the departure-weights result, the intensity for a remainder vector $m$ is $(v_i c_i/G_K)w(m)$. Dividing by the total selected intensity $v_i c_iG_{K-1}/G_K$ gives $w(m)/G_{K-1}$, independent of the source and of the positive routing factor. For a move $i\to j$, the update $n\mapsto n-e_i+e_j$ gives the same remainder $n-e_i$ when the customer is excluded at its destination. For interstation arrivals to a fixed $j$, add the intensities of the routes $i\to j$ with $i\ne j$. Every positive-intensity route has the same remainder law, so their intensity-weighted mixture has that law too.

## Sources

- O. J. Boxma, *Stochastic Performance Modelling*, Eindhoven University of Technology lecture notes, January 5, 2017, <https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf>, §7.8, pp. 61–62: the arrival theorem of Lavenberg and Reiser, also due to Sevcik and Mitrani, and Remark 7.14.
- J.-Y. Le Boudec, *Performance Evaluation of Computer and Communication Systems*, author's version 2.3.2, July 26, 2026, <https://leboudec.github.io/perfeval/book/perf.pdf>, §8.6.5, p. 284, Theorem 8.16 (arrival epochs) and its connection to Theorem 7.12 (selected transitions).
