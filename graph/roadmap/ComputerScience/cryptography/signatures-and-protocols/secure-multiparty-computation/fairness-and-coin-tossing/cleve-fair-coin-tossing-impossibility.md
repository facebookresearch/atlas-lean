# Cleve: impossibility of fair coin tossing

Cleve proved that in every two-party coin-flipping protocol with $r$ rounds, one party can bias the honest party's output by $\Omega(1/r)$ simply by aborting at a well-chosen moment, so fully fair coin tossing is impossible without an honest majority.

**Theorem (Cleve, 1986).** Consider two-party protocols with $r \ge 1$ rounds in which the parties exchange messages in turn over a reliable channel, each party is a probabilistic polynomial-time machine with private random coins, and at the end each party outputs a bit; when both parties are honest, both output the same bit $c$ and $\Pr[c = 1] = 1/2$. If a party stops sending messages, the other party completes the protocol by outputting a bit computed from its own view by a rule fixed in the protocol. Then for every such protocol there is a fail-stop adversary corrupting one of the parties, which follows the protocol honestly and at some point stops, such that $\lvert \Pr[\text{honest party outputs } 1] - 1/2 \rvert = \Omega(1/r)$. Moreover the adversary can be taken from an explicit family of $O(r)$ strategies, each of which runs the protocol honestly up to a fixed round, computes from its own view the bit it would output if the other party aborted at that point, and then aborts or continues for one more message according to that bit; the adversary runs in time polynomial in that of the protocol and needs no computational assumption.

## Expansion

For each round $i$ let $a_i$ and $b_i$ be the bits each party would output if the other aborted immediately after round $i$, so $a_r = b_r = c$ and the initial values are fixed by the protocol. The bias achieved by each of the $O(r)$ strategies can be written in terms of the joint distribution of consecutive values $a_i, b_i, a_{i+1}, b_{i+1}$; summing the advantages of all strategies yields a telescoping sum that equals a constant, because the final values agree with $c$, which is uniform. Hence one of the $O(r)$ strategies has advantage $\Omega(1/r)$. The honest party's values $b_i$ appear only in the analysis: the corrupt party uses only its own value $a_i$, which it can compute from its view, so the attack is realizable.

Key unstated prerequisites needed before this node is ready for formalization:

- Two-party coin-flipping protocols with fail-stop adversaries and default outputs after an abort.
- Backup values computed from a party's own view at each round.
- The averaging (telescoping) argument over $O(r)$ abort strategies.

## Depends on

- [Security with abort against malicious adversaries](../security-with-abort-against-malicious.md)

## Proof depends on

- [Security with abort against malicious adversaries](../security-with-abort-against-malicious.md)

## Sources

- R. Cleve, "Limits on the security of coin flips when half the processors are faulty", Proc. 18th ACM STOC (1986), 364–369, [https://doi.org/10.1145/12130.12168](https://doi.org/10.1145/12130.12168) (the main theorem bounding the bias of $r$-round coin-flipping protocols when half the processors are faulty).
