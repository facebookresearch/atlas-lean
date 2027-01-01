# Finite zero-start reachability makes the reversed run language regular

Let $M$ be a lossy counter machine with at most one instruction for each ordered pair of control states, and let $\ell_0$ be one of its states. Suppose only finitely many configurations can be reached by finite runs from $\ell_0$ with all counters initially zero. Then the complement $\Sigma^*\setminus L_{M,\ell_0}$ of the reversed run language in its configuration alphabet $\Sigma$ is regular, meaning that a finite automaton recognizes it. Equivalently, $L_{M,\ell_0}$ itself is regular.

## Depends on

- [Lossy counter machines with simultaneous operations](simultaneous-op-lossy-counter-machine.md)
- [The reversed run language of a lossy counter machine](lossy-counter-reversed-run-language.md)

## Proof depends on

None.

## Sources

- Wojciech Czerwiński and Łukasz Orlikowski, "Languages of Boundedly-Ambiguous Vector Addition Systems with States", CONCUR 2025, doi:10.4230/LIPIcs.CONCUR.2025.13, arXiv:2504.07669v2, Section 5, Claim 23, pp. 13:14–13:15.
