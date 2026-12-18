# Low-security observational determinism

Fix a transition system on configurations $m$ (for instance the configurations $\langle M, e\rangle$ of a nondeterministic concurrent language), a set of initial configurations, a memory projection giving the value $M(L)$ at each memory location $L$ of a configuration, a relation $\approx_\zeta$ on initial configurations that a low observer at level $\zeta$ cannot distinguish (see [security levels, policies and low equivalence](security-levels-policies-and-low-equivalence.md)) and, at each location, an equivalence relation on its values. A run, finite or infinite, produces the event trace $T = [M_0, M_1, \dots]$ of memory states of its configurations, written $m \Downarrow T$ for a run from $m$. Two traces $T$ and $T'$ are *compatible*, $T \approx_\zeta T'$, if for every location $L$ the sequences $T(L) = [M_0(L), M_1(L), \dots]$ and $T'(L)$ of its contents are [equal up to stuttering and up to one being a prefix of the other](../stuttering-and-prefix-comparisons/location-traces-compatible.md), comparing values by the equivalence of the location. The system is *observationally deterministic* for $\zeta$ if

$$m \approx_\zeta m' \wedge m \Downarrow T \wedge m' \Downarrow T' \implies T \approx_\zeta T'$$

for all runs from initial configurations: every execution looks the same to the low observer, however the scheduler resolves nondeterminism. The condition is [preserved by refinement of the scheduler](restrict.md), that is, by removing transitions.

## Remarks

The source's claims beyond the statement above. On possibilistic conditions: "However, a system that satisfies the possibilistic security condition may have a refinement that does not." (Section 2.2.) "This definition has the advantage over possibilistic security properties that it is immune to refinement attacks, eliminating covert channels based on the observation of the probabilities of possible results." (Section 7.) On the relation on traces: "this decision implies that the $\approx_\zeta$ relation on traces is not an equivalence relation (transitivity fails). To see why, consider the three traces $T_1 = [v_0, v_1]$, $T_2 = [v_0, v_1, v_2]$, $T_3 = [v_0, v_1, v_3]$, we have $T_2 \approx_\zeta T_1$ and $T_1 \approx_\zeta T_3$ but $T_2 \not\approx_\zeta T_3$." (Section 2.4.)

## Sources

- S. Zdancewic and A. C. Myers, "Observational determinism for concurrent program security", *Proceedings of the 16th IEEE Computer Security Foundations Workshop (CSFW 2003)*, pp. 29–43, copy at <https://www.cis.upenn.edu/~stevez/papers/ZM03.pdf>: Section 2.1 (condition (1) and event traces), Section 2.3 (condition (3), low-security observational determinism) and Section 2.4 (the per-location comparison of traces up to stuttering and prefixing, and the example showing it is not transitive).
