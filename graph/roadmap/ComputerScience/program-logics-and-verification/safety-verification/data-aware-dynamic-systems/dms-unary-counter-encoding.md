# Encoding a two-counter machine with two unary relations

Take the data of a two-counter machine: a finite state set $Q$, an initial state $q_0\in Q$, and a finite set of instructions $(q,o,i,r)$, where $q,r\in Q$, $i\in\{1,2\}$, and $o$ is increment, decrement, or zero test. Define a database-manipulating system over the nonnegative integers with distinct unary relations $C_1,C_2$ and a distinct nullary relation $S_q$ for each $q\in Q$. Initially both unary relations are empty and $S_{q_0}$ is the only true proposition. The action set consists exactly of the following actions specified by the instructions from $q$ to $r$ on counter $i$:

- **Increment:** The guard is $S_q$. There are no action parameters and there is one fresh-input variable $v$. Delete $S_q$ and add $C_i(v)$ and $S_r$.
- **Decrement:** The guard is $S_q\land C_i(u)$, with action parameter $u$ and no fresh-input variables. Delete $C_i(u)$ and $S_q$, and add $S_r$.
- **Zero test:** The guard is $S_q\land\neg\exists u\,C_i(u)$. There are no action parameters or fresh-input variables. Delete $S_q$ and add $S_r$.

Abdulla et al. (2016, Appendix D) list $u$ as an action parameter for the zero test, although $u$ is bound in its guard. The parameter list above is empty because the DMS action definition in Section 3 of that paper requires the parameters to be exactly the guard's free variables. Thus the zero test can fire even on an empty active domain when $S_q$ is true.

## Depends on

- [Database-manipulating systems](database-manipulating-systems.md)

## Proof depends on

None.

## Sources

- Parosh Aziz Abdulla, C. Aiswarya, Mohamed Faouzi Atig, Marco Montali, and Othmane Rezine, "Recency-Bounded Verification of Dynamic Database-Driven Systems", PODS (2016), doi:10.1145/2902251.2902300; arXiv:1604.03413v1, Appendix D, Two unary relations with FOL(R) queries, p. 15, and Section 3, action definition, pp. 2–3.
