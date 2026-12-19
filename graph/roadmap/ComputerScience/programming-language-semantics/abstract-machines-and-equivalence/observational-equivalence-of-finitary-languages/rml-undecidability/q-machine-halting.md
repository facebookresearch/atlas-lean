# Halting runs of Q-machines

A Q-machine in Murawski's model has a finite alphabet $\Sigma$ and a finite state set partitioned into addition states $Q_A$, fetch states $Q_F$, and final states $F$. A run starts with the empty Q-store in a designated addition state $q_0\in Q_A$. The two transition functions are

$$
 \delta_{\mathrm{ADD}}:Q_A\to Q\times\Sigma,\qquad
 \delta_{\mathrm{FETCH}}:Q_F\times\Sigma\to Q,\qquad Q=Q_A\sqcup Q_F\sqcup F.
$$

In an addition state $q$, if $\delta_{\mathrm{ADD}}(q)=(q',a)$, the machine appends $a$ and enters $q'$. In a fetch state $q$, a successful fetch returning $a$ takes it to $\delta_{\mathrm{FETCH}}(q,a)$; a failed fetch gives no transition. There are no transitions from final states.

The machine **halts** if there exists a finite run ending in $F$ in which every store entry has been accessed. Reaching a final state with unread entries is not sufficient.

## Depends on

- [Q-stores and their two operations](q-store.md)

## Proof depends on

None (definition).

## Sources

- C. Cotton-Barratt, D. Hopkins, A. S. Murawski and C.-H. L. Ong, [“Fragments of ML Decidable by Nested Data Class Memory Automata”](https://doi.org/10.1007/978-3-662-46678-0_16), [extended version, Appendix C.1, Definition 4](https://arxiv.org/pdf/1501.04511v1), with $q_0\in Q$.
- A. S. Murawski, [“Functions with local state: Regularity and undecidability”](https://doi.org/10.1016/j.tcs.2004.12.036), *Theoretical Computer Science* 338 (2005), Section 6.1, for the machine model with $q_0\in Q_A$ and its complete-run halting condition.
