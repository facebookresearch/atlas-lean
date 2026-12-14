# Czumaj–Rytter: optimal randomized broadcast in O(D log(n/D) + log² n) rounds in unknown radio networks

In directed n-node radio networks of unknown topology with source eccentricity D ≥ 1, a randomized algorithm completes broadcast in O(D log(n/D) + log² n) rounds with high probability, and a deterministic oblivious algorithm completes broadcast in O(n log² max{D,2}) rounds.

**Theorem (Czumaj and Rytter, 2006).** A *directed radio network* is a directed graph on $n$ nodes with a source node $s$ from which every node is reachable; its *eccentricity* $D$ is the maximum distance from $s$ to any node. Nodes operate in synchronous rounds; in each round a node either transmits or listens, and a listening node receives a message exactly when precisely one of its in-neighbours transmits, with no collision detection. The topology is unknown to the nodes, which have distinct identifiers in $\{1, \dots, n\}$ and know $n$ and $D$; we assume $n \ge 2$, so $D \ge 1$ (for $n = 1$ there is nothing to do), and write $\log x$ for $\log_2 \max\{x, 2\}$. *Broadcast* requires the message of $s$ to reach every node.

1. There is a randomized broadcasting algorithm that completes broadcast in $O(D \log(n/D) + \log^2 n)$ rounds with high probability. In particular it completes broadcast in any $n$-node radio network in $O(n)$ rounds with high probability.
2. For comparison: $\Omega(\log^2 n)$ rounds are necessary in every execution of any algorithm on suitable undirected networks of radius $2$ (Alon, Bar-Noy, Linial and Peleg), and $\Omega(D \log(n/D))$ expected rounds are necessary for randomized algorithms without knowledge of the topology on suitable undirected networks with given $n$ and $D$ (Kushilevitz and Mansour); both apply to directed networks in which every edge is present in both directions. These bounds concern different parameter families and success modes: the first is a pointwise bound, the second a bound on the expectation, which does not by itself imply a lower bound on a deadline met with high probability. The upper bound of item 1 matches them in this sense, and no stronger optimality claim is made here.
3. There is a deterministic oblivious broadcasting algorithm, in which whether a node transmits in a round depends only on its identifier, the round number and whether it is informed, that completes broadcast in $O(n \log^2 D)$ rounds on every directed network with $n$ nodes and eccentricity $D$, the network being chosen adversarially with knowledge of the algorithm. With the clipped logarithm the bound is at least of order $n$ for $D = 1$, as it must be, since at least one transmission is needed.

## Expansion

The randomized algorithm refines the Decay strategy of Bar-Yehuda, Goldreich and Itai. In every round each informed node transmits with a probability taken from a fixed *selecting sequence* of probabilities, the same for all nodes and indexed by the round number; Decay effectively cycles through $2^{-1}, 2^{-2}, \dots$ down to about $1/n$, and the source's main improvement is a better selecting sequence with a stronger per-hop property, which accounts for the $\log(n/D)$ term in place of $\log n$. The proof bounds, for a node with any number of informed in-neighbours, the probability that it is informed within a given window of rounds, and a path argument along a shortest path from the source with a concentration bound over the hops yields $O(D \log(n/D) + \log^2 n)$ rounds with high probability. The deterministic algorithm applies the same approach with a deterministic selecting family in place of the random transmissions.

Key unstated prerequisites needed before this node is ready for formalization:

- The directed radio network model without collision detection, the source's conventions on spontaneous transmissions, and exactly which of $n$ and $D$ the algorithms are given.
- The selecting sequence of transmission probabilities and the per-round success probability for a node with $k$ informed in-neighbours.
- A concentration bound for the sum of the per-hop waiting times along a shortest path.
- Oblivious deterministic algorithms and the combinatorial selecting families used for part 3.

## Depends on

- [Alon–Bar-Noy–Linial–Peleg: radio broadcast needs Ω(log² n) rounds on radius-2 networks](alon-et-al-radio-broadcast-lower-bound.md)
- [Kushilevitz–Mansour: randomized radio broadcast needs Ω(D log(N/D)) expected time](kushilevitz-mansour-radio-lower-bound.md)

## Proof depends on

- [Alon–Bar-Noy–Linial–Peleg: radio broadcast needs Ω(log² n) rounds on radius-2 networks](alon-et-al-radio-broadcast-lower-bound.md)
- [Kushilevitz–Mansour: randomized radio broadcast needs Ω(D log(N/D)) expected time](kushilevitz-mansour-radio-lower-bound.md)
- [Bar-Yehuda–Goldreich–Itai: randomized broadcast in multi-hop radio networks in O((D + log(n/ε)) log n) rounds](bar-yehuda-goldreich-itai-decay.md)

## Sources

- Artur Czumaj and Wojciech Rytter, "Broadcasting algorithms in radio networks with unknown topology", Journal of Algorithms 60(2) (2006), 115–143, [https://doi.org/10.1016/j.jalgor.2004.08.001](https://doi.org/10.1016/j.jalgor.2004.08.001) (main results).
- Artur Czumaj and Wojciech Rytter, "Broadcasting algorithms in radio networks with unknown topology", Proceedings of the 44th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2003), IEEE (2003), 492–501, [https://doi.org/10.1109/sfcs.2003.1238222](https://doi.org/10.1109/sfcs.2003.1238222) (main results, stated in the abstract).
