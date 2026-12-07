# Non-robustness of wait-free consensus hierarchies

Several standard formulations of the wait-free consensus hierarchy are not robust: combining multiple objects or types of strictly lower hierarchy levels can solve wait-free consensus for more processes than the hierarchy level of any constituent type.

Following Jayanti, a wait-free hierarchy mapping each shared object type $T$ to a level $h(T) \in \mathbb{N} \cup \{\infty\}$ is *robust* if no finite set of object types $\{T_1, \dots, T_k\}$ with $h(T_i) < n$ for all $i$ can wait-free implement an object of level $n$ (in particular, $n$-process consensus). Jayanti distinguishes four hierarchies by whether multiple instances of a type are allowed ($h_m$ vs. $h_1$) and whether atomic read/write registers are freely available ($h_m^r, h_1^r$ vs. $h_m, h_1$).

**Theorem (Jayanti; Lo and Hadzilacos).**

1. **Single-instance and resource-bounded hierarchies (Jayanti, 1997).** The single-instance hierarchy $h_1^r$ (using one instance of a type together with registers) and its resource-bounded variants are not robust even for deterministic types: Jayanti's `weak-sticky` object type satisfies $h_1^r(\text{weak-sticky}) = 2$ and $h_m^r(\text{weak-sticky}) = \infty$, because $n - 1$ instances of `weak-sticky` together with atomic registers are both necessary and sufficient to solve wait-free $n$-process consensus (in particular, two instances solve $3$-process consensus, strictly exceeding level $2$).
2. **Nondeterministic types in $h_m^r$ (Lo and Hadzilacos, 2000).** For nondeterministic sequential object types, the multi-instance hierarchy with registers $h_m^r$ is not robust: there exist nondeterministic object types whose individual consensus numbers in $h_m^r$ are strictly smaller than $n$, yet whose combination together with atomic read/write registers solves wait-free $n$-process consensus.

## Expansion

This frontier umbrella node records the robustness failures of wait-free consensus hierarchies and breaks down into the following atomic prerequisites:

- **Hierarchy definitions ($h_1$, $h_1^r$, $h_m$, $h_m^r$):** define Jayanti's four consensus-number hierarchies and the robustness predicate over finite type collections.
- **Deterministic `weak-sticky` separation for $h_1^r$:** define Jayanti's `weak-sticky` type, prove that $n - 1$ instances plus registers are necessary for $n$-process consensus (Section 4.3, yielding $h_1^r(\text{weak-sticky}) = 2$), and construct the wait-free $n$-process consensus protocol from $n - 1$ instances (Section 4.2, yielding $h_m^r(\text{weak-sticky}) = \infty$).
- **Nondeterministic separation for $h_m^r$:** define Lo and Hadzilacos's nondeterministic types, prove their individual $h_m^r$ upper bounds, and verify the combined wait-free $n$-process consensus protocol.

## Depends on

- [Consensus number](../part-01/consensus-number.md)
- [Separation in the wait-free hierarchy](../part-02/separation-in-the-wait-free-hierarchy.md)
- [Progress conditions for concurrent implementations](../part-01/progress-conditions-for-concurrent.md)

## Proof depends on

- [Valency arguments for consensus](../part-02/valency-arguments-for-consensus.md)
- [Consensus number](../part-01/consensus-number.md)
- [Separation in the wait-free hierarchy](../part-02/separation-in-the-wait-free-hierarchy.md)

## Sources

- P. Jayanti, "Robust Wait-Free Hierarchies", *Journal of the ACM* 44(4):592–614, 1997, [doi:10.1145/263867.263888](https://doi.org/10.1145/263867.263888), Sections 2–5.
- W.-K. Lo and V. Hadzilacos, "All of Us Are Smarter Than Any of Us: Nondeterministic Wait-Free Hierarchies Are Not Robust", *SIAM Journal on Computing* 30(3):689–728, 2000, [doi:10.1137/S0097539798335766](https://doi.org/10.1137/S0097539798335766), Theorem 1.1.
- E. Ruppert, "Determining Consensus Numbers", *SIAM Journal on Computing* 30(4):1156–1168, 2000, [doi:10.1137/S0097539797329439](https://doi.org/10.1137/S0097539797329439), Section 1.
