# Perfect MPC against general adversary structures

Hirt and Maurer characterized the adversary structures for which perfect multiparty computation is possible: no two corruptible sets may cover all players against passive adversaries, and no three against active ones.

**Theorem (Hirt–Maurer, 2000).** Let $P$ be a set of $n \ge 2$ players connected by pairwise secure synchronous channels, with no broadcast channel, and let $\mathcal{Z}$ be an adversary structure: a family of subsets of $P$ closed under taking subsets, listing the sets of players that the adversary may corrupt (statically). (a) Every function can be computed with perfect security against a passive (semi-honest) adversary corrupting any one set in $\mathcal{Z}$ if and only if no two sets in $\mathcal{Z}$ cover $P$ (condition $Q^{(2)}$). (b) Every function can be computed with perfect security against an active (malicious) adversary corrupting any one set in $\mathcal{Z}$ if and only if no three sets in $\mathcal{Z}$ cover $P$ (condition $Q^{(3)}$). For the threshold structure of all sets of at most $t$ players, with $0 \le t < n$, condition $Q^{(2)}$ is $2t < n$ and condition $Q^{(3)}$ is $3t < n$, recovering the perfect-security thresholds of Ben-Or, Goldwasser and Wigderson; statistical security with a broadcast channel, which allows $2t < n$ against active adversaries, is a different setting not covered here.

## Expansion

The protocols are built by player simulation: a structure satisfying the condition is decomposed recursively, simulating each player of a threshold protocol for four players (or three players in the passive case) by a group of real players, so that a threshold-secure protocol run by virtual players becomes secure against the general structure. Necessity follows by reducing a protocol for a structure violating the condition to a two-party or three-party protocol that would contradict known impossibility results.

Key unstated prerequisites needed before this node is ready for formalization:

- Monotone adversary structures and the $Q^{(2)}$ and $Q^{(3)}$ conditions.
- Perfectly secure threshold multiparty protocols such as BGW.
- Player simulation and recursive protocol composition.

## Depends on

- [Perfect active security of the BGW protocol for t < n/3](bgw-malicious-security-theorem.md)

## Proof depends on

- [Perfect active security of the BGW protocol for t < n/3](bgw-malicious-security-theorem.md)
- [Shamir threshold secret sharing](../secret-sharing-schemes/shamir-secret-sharing.md)

## Sources

- M. Hirt and U. Maurer, "Player Simulation and General Adversary Structures in Perfect Multiparty Computation", J. Cryptology 13(1) (2000), 31–60, [https://doi.org/10.1007/s001459910003](https://doi.org/10.1007/s001459910003) (the characterization theorems for perfect security against passive and active general adversaries, with the player-simulation construction).
