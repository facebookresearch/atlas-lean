# Non-robustness of wait-free consensus hierarchies

The deterministic case asks for matching bounds on the number of `weak-sticky` objects needed for wait-free consensus with registers. The nondeterministic case compares the separate and joint power of `booster` and `negation` with registers. The individual bound for `booster` and the joint protocol must use the same specification.

## Expansion

- Define the remaining hierarchies $h_1$, $h_1^r$ and $h_m$ and the implementation-based robustness condition for finite collections of types.
- Specify `weak-sticky` and check both directions of the proposed $n-1$ instance bound for $n$-process consensus with registers.
- Establish the resulting separation for the single-instance hierarchy with registers and its resource-bounded variants.
- Give a `booster` specification whose transitions stay in the legal state space.
- Check the consensus-number upper bound for `booster` from arbitrary legal initial states.
- Verify the joint consensus protocol from fresh `negation` and `booster` objects and registers before concluding non-robustness for $h_m^r$.

## Depends on

- [Shared objects with nondeterministic responses](shared-objects-with-nondeterministic-responses.md)
- [Wait-free binary consensus with nondeterministic objects](wait-free-binary-consensus.md)
- [Robustness of wait-free hierarchies with registers](robustness-of-wait-free-hierarchies.md)
- [Consensus number](../consensus-number.md)
- [Separation in the wait-free hierarchy](../separation-in-the-wait-free-hierarchy.md)
- [Progress conditions for concurrent implementations](../progress-conditions-for-concurrent.md)
- [The negation object type](negation-object.md)

## Proof depends on

- [Valency arguments for consensus](../valency-arguments-for-consensus.md)
- [Equality negation](equality-negation.md)
- [Registers cannot solve two-process equality negation](registers-cannot-solve-equality-negation.md)
- [One fresh negation object solves equality negation](negation-solves-equality-negation.md)
- [Critical nodes in two-process computation trees](critical-nodes-in-two-process-computation-trees.md)
- [The negation type has consensus number one](negation-has-consensus-number-one.md)
- [Herlihy's wait-free universal construction with helping](herlihy-wait-free-universal-construction.md)

## Sources

- P. Jayanti, "Robust Wait-Free Hierarchies", *Journal of the ACM* 44(4):592–614, 1997, [doi:10.1145/263867.263888](https://doi.org/10.1145/263867.263888), Sections 2–5 (not read; unverified).
- W.-K. Lo and V. Hadzilacos, [“All of Us Are Smarter than Any of Us: Nondeterministic Wait-Free Hierarchies Are Not Robust”](https://www.cs.toronto.edu/~vassos/research/publications/LH01/paper.ps.gz), authors’ copy linked from [Hadzilacos’s publications list](https://www.cs.toronto.edu/~vassos/research/list-of-publications.html): §4.2, Figure 4.2, p. 11 (state space and transitions to check), §5, Figure 5.1 and Theorem 5.2, pp. 13–14 (joint protocol to verify), §7, Theorem 7.10, p. 25 (`negation`), and §8, Theorem 8.15, p. 38 (`booster` bound to verify).
- Lo and Hadzilacos, [publisher’s edition](https://doi.org/10.1137/S0097539798335766), *SIAM Journal on Computing* 30(3), 689–728 (2000) (not read; unverified).
- E. Ruppert, "Determining Consensus Numbers", *SIAM Journal on Computing* 30(4):1156–1168, 2000, [doi:10.1137/S0097539797329439](https://doi.org/10.1137/S0097539797329439), Section 1 (consensus numbers of types and sets of types, p. 1156, [author’s copy](https://www.eecs.yorku.ca/~eruppert/papers/dcn.pdf)).
