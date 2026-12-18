# Non-robustness of wait-free consensus hierarchies

Several standard formulations of the wait-free consensus hierarchy are not robust: combining multiple objects or types of strictly lower hierarchy levels can solve wait-free consensus for more processes than the hierarchy level of any constituent type.

Following Jayanti, a wait-free hierarchy mapping each shared object type $T$ to a level $h(T) \in \mathbb{N} \cup \{\infty\}$ is *robust* if no finite set of object types $\{T_1, \dots, T_k\}$ with $h(T_i) < n$ for all $i$ can wait-free implement an object of level $n$ (in particular, $n$-process consensus). Jayanti distinguishes four hierarchies by whether multiple instances of a type are allowed ($h_m$ vs. $h_1$) and whether atomic read/write registers are freely available ($h_m^r, h_1^r$ vs. $h_m, h_1$).

**Theorem (Jayanti; Lo and Hadzilacos).**

1. **Single-instance and resource-bounded hierarchies (Jayanti, 1997).** The single-instance hierarchy $h_1^r$ (using one instance of a type together with registers) and its resource-bounded variants are not robust even for deterministic types: Jayanti's `weak-sticky` object type satisfies $h_1^r(\text{weak-sticky}) = 2$ and $h_m^r(\text{weak-sticky}) = \infty$, because $n - 1$ instances of `weak-sticky` together with atomic registers are both necessary and sufficient to solve wait-free $n$-process consensus (in particular, two instances solve $3$-process consensus, strictly exceeding level $2$).
2. **Nondeterministic types in $h_m^r$ (Lo and Hadzilacos).** The consensus hierarchy with registers is not robust when nondeterministic types are allowed. There are two fixed finite nondeterministic types, each with consensus number $1$, such that for every integer $n \ge 1$ their instances together with atomic read/write registers suffice for wait-free binary consensus among $n$ processes.

## Expansion

- Define the three remaining hierarchies $h_1$, $h_1^r$ and $h_m$ and the corresponding implementation-based robustness condition.
- Specify `weak-sticky` and establish the matching upper and lower bounds on the number of instances needed with registers.
- Specify `booster` and establish its individual consensus number.
- Verify the joint consensus protocol for `negation` and `booster` with registers.

## Depends on

- [Shared objects with nondeterministic responses](shared-objects-with-nondeterministic-responses.md)
- [Wait-free binary consensus with nondeterministic objects](wait-free-binary-consensus.md)
- [Robustness of wait-free hierarchies with registers](robustness-of-wait-free-hierarchies.md)
- [Consensus number](../consensus-number.md)
- [Separation in the wait-free hierarchy](../separation-in-the-wait-free-hierarchy.md)
- [Progress conditions for concurrent implementations](../progress-conditions-for-concurrent.md)

## Proof depends on

- [Valency arguments for consensus](../valency-arguments-for-consensus.md)
- [Equality negation](equality-negation.md)
- [Registers cannot solve two-process equality negation](registers-cannot-solve-equality-negation.md)
- [The negation object type](negation-object.md)
- [One fresh negation object solves equality negation](negation-solves-equality-negation.md)
- [Critical nodes in two-process computation trees](critical-nodes-in-two-process-computation-trees.md)
- [The negation type has consensus number one](negation-has-consensus-number-one.md)
- [Herlihy's wait-free universal construction with helping](herlihy-wait-free-universal-construction.md)

## Sources

- P. Jayanti, "Robust Wait-Free Hierarchies", *Journal of the ACM* 44(4):592–614, 1997, [doi:10.1145/263867.263888](https://doi.org/10.1145/263867.263888), Sections 2–5 (not read; unverified).
- W.-K. Lo and V. Hadzilacos, [“All of Us Are Smarter than Any of Us: Nondeterministic Wait-Free Hierarchies Are Not Robust”](https://www.cs.toronto.edu/~vassos/research/publications/LH01/paper.ps.gz), *SIAM Journal on Computing* 30(3), 689–728 (2000), locators in the authors’ copy linked from [Hadzilacos’s publications list](https://www.cs.toronto.edu/~vassos/research/list-of-publications.html): §§1.1–1.2, pp. 2–3 (non-robustness and the fixed pair), §4, p. 8 (finiteness), §5, Theorem 5.2 and Corollary 5.3, p. 14 (joint power and non-robustness), Theorem 7.10, p. 25, and Theorem 8.15, p. 38 (individual levels).
- E. Ruppert, "Determining Consensus Numbers", *SIAM Journal on Computing* 30(4):1156–1168, 2000, [doi:10.1137/S0097539797329439](https://doi.org/10.1137/S0097539797329439), Section 1 (consensus numbers of types and sets of types, p. 1156, [author’s copy](https://www.eecs.yorku.ca/~eruppert/papers/dcn.pdf)).
