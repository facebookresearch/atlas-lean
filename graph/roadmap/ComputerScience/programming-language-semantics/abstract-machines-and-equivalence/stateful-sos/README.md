# Compositionality of stateful SOS semantics

An operator can change the state between two steps of its argument. Two programs that agree when run on their own need not agree under that operator. For rules given by primitive recursive functions, there is no general test for whether substitution preserves the whole trace, nor for whether it preserves just the termination outcome.

- [Stateful SOS specifications and their transitions](specifications.md)
- [Trace and termination equivalence for stateful SOS](observations.md)
- [Primitive recursive presentations of stateful SOS](presentations.md)
- [Undecidability of trace compositionality for stateful SOS](trace-compositionality.md)
- [Undecidability of termination compositionality for stateful SOS](termination-compositionality.md)

The distinction is between observations of a run and observations that allow interference. The paper also studies resumption semantics, which lets the environment choose a fresh input state at every step. That semantics is compositional for all stateful SOS specifications. For the two observations of uninterrupted runs, the paper gives sufficient syntactic conditions: the streamlined format for traces and the cool format for termination.

## Sources

- S. Goncharov, S. Milius, L. Schröder, S. Tsampas and H. Urbat, [*Stateful Structural Operational Semantics*](https://doi.org/10.4230/LIPIcs.FSCD.2022.30), FSCD 2022, LIPIcs 228, article 30, §4.2, Theorem 4.6 and Example 4.10 (interference and observations), §4.3, Theorem 4.12 (undecidability), §5, Definitions 5.2 and 5.8 and Theorems 5.4 and 5.11 (sufficient conditions).
