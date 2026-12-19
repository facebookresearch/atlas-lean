# Bar-Yehuda–Goldreich–Itai: randomized broadcast in multi-hop radio networks in O((D + log(n/ε)) log n) rounds

In a multi-hop radio network without collision detection, with $n$ processors and diameter $D$, a randomized protocol that needs no knowledge of the topology completes broadcast within $O((D + \log(n/\varepsilon)) \log n)$ time slots with probability at least $1 - \varepsilon$, which is optimal up to a logarithmic factor.

**Theorem (Bar-Yehuda, Goldreich and Itai, 1992).** A *multi-hop radio network* is a connected undirected graph $G$ with $n$ vertices (processors) and diameter $D$, operating in synchronous time slots. In each slot every processor acts either as a transmitter or as a receiver, and a receiver obtains a message in that slot if and only if exactly one of its neighbours transmits; there is no collision detection, so a receiver several of whose neighbours transmit hears nothing, as if no neighbour had transmitted. Processors do not know the topology of $G$; every processor knows an upper bound $N \ge n$ (the bounds below hold with $N$ in place of $n$), and all processors share a global slot counter, so that phases of the protocol begin at the same slot for all processors. The source holds the message at slot $0$. *Broadcast* requires that a message held initially by one source processor reach all processors. Then for every $\varepsilon \in (0, 1)$ there is a randomized broadcast protocol, in which every processor stops transmitting after a fixed number of phases following its first receipt of the message (no processor needs to detect that broadcast is complete), such that with probability at least $1 - \varepsilon$ every processor holds the message within

$$
O\big((D + \log(n / \varepsilon)) \cdot \log n\big)
$$

time slots.

With $\varepsilon = 1/n$ the bound reads $O(D \log n + \log^2 n)$. For comparison, $\Omega(\log^2 n)$ rounds are necessary even for centrally designed schedules on networks of radius $2$ (Alon, Bar-Noy, Linial and Peleg), a bound that holds for every execution of any protocol, and $\Omega(D \log(n/D))$ expected rounds are necessary for randomized protocols without knowledge of the topology (Kushilevitz and Mansour); hence the bound is within a logarithmic factor of optimal.

## Expansion

The protocol is built from the *Decay* procedure: in a phase of $k = 2\lceil \log_2 N \rceil$ slots, a processor holding the message transmits in the first slot, and after each slot it continues, with probability $1/2$, to transmit in the next slot, stopping otherwise. If a receiver has $d \ge 1$ neighbours running Decay in the same phase, then, conditional on everything before the phase, the probability that some slot of the phase has exactly one transmitting neighbour is at least a constant $\beta > 0$ (the source shows $\beta \ge 1/2$ for $k \ge 2 \log_2 d$). Every processor runs Decay in each of the $T = O(\log(N/\varepsilon))$ phases following its first receipt. Fix a shortest path $s = v_0, v_1, \dots, v_D$ to a target $v$. While $v_{i+1}$ is uninformed and $v_i$ is informed and still active, each phase informs $v_{i+1}$ with conditional probability at least $\beta$, whatever happened before, even though the set of contending neighbours depends on earlier phases and $v_{i+1}$ may also be informed through other routes, which only helps. Hence the number of phases until $v$ is informed is stochastically dominated by a sum of $D$ independent geometric random variables with success probability $\beta$, as long as no processor on the path has become inactive; a Chernoff bound for this dominating sum, together with the cap of $T$ active phases per processor, shows that $v$ is informed within $O(D + \log(N/\varepsilon))$ phases except with probability $\varepsilon / N$, and a union bound over the at most $N$ targets gives the theorem.

Key unstated prerequisites needed before this node is ready for formalization:

- The radio network model without collision detection, as stated above, including the convention for a slot with several transmitting neighbours.
- Procedure Decay and the lemma that, for any number $d \ge 1$ of competing transmitters, a receiver obtains the message within one run of Decay with probability bounded below by an absolute constant.
- A tail bound for sums of independent geometric random variables, to pass from per-hop success to the whole path within the stated number of phases.

## Depends on

None.

## Proof depends on

None.

## Sources

- Reuven Bar-Yehuda, Oded Goldreich and Alon Itai, "On the time-complexity of broadcast in multi-hop radio networks: an exponential gap between determinism and randomization", Journal of Computer and System Sciences 45(1) (1992), 104–126, [https://doi.org/10.1016/0022-0000(92)90042-h](https://doi.org/10.1016/0022-0000%2892%2990042-h) (main randomized result, stated in the abstract).
