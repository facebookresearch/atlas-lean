# Counter consolidation preserves zero-start reachability finiteness

Let $M$ be a lossy counter machine with $n\ge 1$ counters and let $\ell_0$ be one of its states. Form $M'$ by keeping all original states and instructions and adding two distinct fresh states $r$ and $s$. Add an instruction from each original state to $r$ that skips all counters. For each $i$ with $2\le i\le n$, add an instruction from $r$ to itself that increments counter $1$, decrements counter $i$, and skips the others. Add one instruction from $r$ to $s$ and one from $s$ to itself, each decrementing counter $1$ and skipping all other counters. Add no other instructions. The set of configurations reachable by finite runs from $(\ell_0,(0,\ldots,0))$ in $M'$ is finite if and only if the set reachable from the same configuration in $M$ is finite.

## Depends on

- [Lossy counter machines with simultaneous operations](simultaneous-op-lossy-counter-machine.md)

## Proof depends on

None.

## Sources

- Wojciech Czerwiński and Łukasz Orlikowski, "Languages of Boundedly-Ambiguous Vector Addition Systems with States", CONCUR 2025, doi:10.4230/LIPIcs.CONCUR.2025.13, arXiv:2504.07669v2, Section 5, construction and preservation argument before Claim 22, p. 13:13 and Figure 4.
