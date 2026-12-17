# The unary DMS encoding preserves and reflects control-state reachability

Let $M$ be a two-counter machine with initial control state $q_0$, and let $q_f$ be one of its control states. A machine configuration is $(q',c_1,c_2)$, where $q'$ is a control state and $c_1,c_2$ are nonnegative integers. An instruction $(q,o,i,r)$ is enabled at $(q',c_1,c_2)$ if and only if $q'=q$ and the condition for $o$ holds: increment has no additional condition, decrement requires $c_i>0$, and zero test requires $c_i=0$. Executing an enabled instruction changes the control state to $r$ and leaves the counter other than $i$ unchanged. Increment adds one to $c_i$, decrement subtracts one from $c_i$, and zero test leaves $c_i$ unchanged.

In the two-unary-relation DMS encoding of $M$ with parameter-free zero tests, a finite execution from the initial database reaches an instance in which $S_{q_f}$ is true if and only if a finite sequence of enabled instructions from $(q_0,0,0)$ reaches a machine configuration with control state $q_f$. Both sides allow zero steps.

## Depends on

- [Database-manipulating systems](database-manipulating-systems.md)
- [Encoding a two-counter machine with two unary relations](dms-unary-counter-encoding.md)

## Proof depends on

None.

## Sources

- Parosh Aziz Abdulla, C. Aiswarya, Mohamed Faouzi Atig, Marco Montali, and Othmane Rezine, "Recency-Bounded Verification of Dynamic Database-Driven Systems", PODS (2016), doi:10.1145/2902251.2902300; arXiv:1604.03413v1, Appendix D, Counter machines and Two unary relations with FOL(R) queries, p. 15.
