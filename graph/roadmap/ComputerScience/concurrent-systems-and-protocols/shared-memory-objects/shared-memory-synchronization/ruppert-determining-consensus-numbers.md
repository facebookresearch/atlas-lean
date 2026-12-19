# Ruppert's characterization of consensus numbers of read-modify-write and readable types

Wait-free consensus among n processes can be solved from registers and objects of a deterministic read-modify-write type, or of a type whose entire state can be read atomically, exactly when the type is n-discerning, a combinatorial condition that is decidable for finite types.

**Theorem (Ruppert, 2000).** Consider $n \ge 2$ asynchronous processes $P_1, \dots, P_n$, any of which may halt, using wait-free algorithms with shared deterministic linearizable objects whose initial states the algorithm designer may choose; *$n$-consensus* requires each nonfaulty process to output a value, all outputs equal (consistency) and each output the input of some process (validity). An *RMW type* is given by a state set $V$ and a set $F$ of functions $V \to V$: the operation $\mathrm{RMW}_f$, $f \in F$, atomically replaces the current value $x$ by $f(x)$ and returns $x$. It is *$n$-discerning* if there are $v_0 \in V$, a partition of $\{P_1, \dots, P_n\}$ into two nonempty teams $A$ and $B$, and functions $f_1, \dots, f_n \in F$ such that, for all $j$,

$$
V_{A,j} \cap V_{B,j} = \emptyset, \qquad v_0 \notin V_{A,j} \text{ if } P_j \in B, \qquad v_0 \notin V_{B,j} \text{ if } P_j \in A,
$$

where $V_{A,j}$ is the set of values $(f_{i_\alpha} \circ \cdots \circ f_{i_1})(v_0)$ with $\alpha \ge 1$, $i_1, \dots, i_\alpha$ distinct indices different from $j$, and $P_{i_1} \in A$, and $V_{B,j}$ is defined in the same way with $P_{i_1} \in B$. A *readable type* here is a deterministic type with state set $Q$, arbitrary deterministic update operations, each returning a response and changing the state, and an operation $\mathrm{read}$ that returns the entire current state atomically without changing it. (Ruppert's readable types allow a state made of components read separately; when the state has infinitely many components, or when separate reads could see different generations, a final state cannot be observed in one step, and this statement covers only the atomically readable case.) For a state $q_0$, a partition of the processes into nonempty teams $A$ and $B$, update operations $op_1, \dots, op_n$ and an index $j$, let $R_{A,j}$ be the set of pairs $(r, q)$ such that some sequence of distinct processes $P_{i_1}, \dots, P_{i_\alpha}$, with $P_{i_1} \in A$ and $P_j = P_{i_\beta}$ for some $\beta \le \alpha$, applying $op_{i_1}, \dots, op_{i_\alpha}$ in this order from $q_0$, returns $r$ to $P_j$ and ends in state $q$; define $R_{B,j}$ in the same way with $P_{i_1} \in B$. The type is *$n$-discerning* if for some such choice $R_{A,j} \cap R_{B,j} = \emptyset$ for every $j$. Then:

- objects of an RMW type $T$ together with registers solve $n$-consensus if and only if $T$ is $n$-discerning, and in that case $n - 1$ objects of type $T$ and $2(n - 1)$ registers suffice;
- objects of a readable type $T$ together with registers solve $n$-consensus if and only if $T$ is $n$-discerning, and in that case $n - 1$ objects of type $T$ and $2(n - 1)$ registers suffice;
- for RMW types with a finite state set and finitely many functions, and for readable types with finitely many states and operations, it is decidable, given $n$ and $T$, whether $n$-consensus can be solved using registers and objects of type $T$.

## Expansion

Necessity is a bivalence argument: every $n$-process consensus protocol has a critical configuration in which the next step of every process accesses the same object, and analysing the responses that each process can obtain there, starting with a process of either team, shows that the type is $n$-discerning. Sufficiency is constructive: an $n$-discerning object together with two registers solves a team-restricted version of $n$-consensus in which the processes are split into two teams, and a tournament of such team-restricted protocols, using objects for decreasing numbers of processes, solves $n$-consensus with $n - 1$ objects and $2(n - 1)$ registers in $O(n)$ steps per process. Decidability follows because, for finite specifications, the conditions can be checked for each of the finitely many choices of initial state, teams and assigned operations. With Herlihy's universal construction the characterization also decides when objects of type $T$ and registers implement every object for $n$ processes.

Key unstated prerequisites needed before this node is ready for formalization:

- Deterministic, oblivious, linearizable object types, their sequential specifications, and the classes of RMW and readable types.
- Wait-free consensus protocols, configurations, valency, and the existence of critical configurations.
- Team-restricted consensus and the tournament composition that turns it into $n$-consensus.
- Herlihy's universality of consensus, for the consequences about implementing arbitrary objects.

## Depends on

- [Consensus number](../consensus-number.md)
- [The asynchronous shared-memory model](../the-asynchronous-shared-memory-model.md)
- [Linearizability](../linearizability.md)
- [Nontrivial read-modify-write registers solve two-process consensus](../nontrivial-read-modify-write-registers-solve.md)

## Proof depends on

- [Consensus number](../consensus-number.md)
- [The asynchronous shared-memory model](../the-asynchronous-shared-memory-model.md)
- [Linearizability](../linearizability.md)
- [Nontrivial read-modify-write registers solve two-process consensus](../nontrivial-read-modify-write-registers-solve.md)
- [Valency arguments for consensus](../valency-arguments-for-consensus.md)
- [Herlihy's wait-free universal construction with helping](herlihy-wait-free-universal-construction.md)

## Sources

- Eric Ruppert, "Determining consensus numbers", *SIAM Journal on Computing* 30(4), 2000, 1156–1168, [https://doi.org/10.1137/s0097539797329439](https://doi.org/10.1137/s0097539797329439) (Section 2 for the model; Definition 1, Theorems 3 and 9 and Corollary 11 for RMW types; Definition 13, Theorems 15 and 18 and Corollary 20 for readable types; Corollaries 10 and 19 for implementing arbitrary objects).
