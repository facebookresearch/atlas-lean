# Local checking and correction: locally correctable network protocols can be made self-stabilizing

If every illegitimate global state of a network protocol shows up as a violated closed predicate on some link, and link-wise resets can repair violations without cyclic interference, the protocol can be transformed into a self-stabilizing one whose stabilization time is proportional to the height of that interference order.

**Theorem (Varghese and Lynch, in Varghese's 1992 thesis; method of Awerbuch, Patt-Shamir and Varghese, 1991).** Let $N = \mathrm{Net}(G, \mathcal{N})$ be a network automaton: node automata $N_u$ at the vertices of a graph $G$, where every edge $(u,v)$ carries unit-storage data links $C_{u,v}$ and $C_{v,u}$ (each link holds at most one packet and signals when it is free) and has a designated leader endpoint. The $(u,v)$ *link subsystem* consists of $N_u$, $C_{u,v}$, $C_{v,u}$ and $N_v$. A *link predicate set* $\mathcal{L} = \{L_{u,v}\}$ assigns to every edge a predicate on the states of its link subsystem, with $L_{u,v}$ and $L_{v,u}$ equal up to orientation and with some global state satisfying all of them. $N$ is *locally checkable* for a global predicate $L$ using $\mathcal{L}$ if every global state satisfying all $L_{u,v}$ satisfies $L$ and every $L_{u,v}$ is closed under the transitions of $N$. A *local reset function* $f$ with respect to $\mathcal{L}$ and a partial order $<$ on edges maps a node state $s_u$ and a neighbour $v$ to a node state $f(s_u, v)$ such that (correction) resetting both endpoints and emptying both links of an edge establishes $L_{u,v}$, and (stability) if $L_{u,v}$ holds and $\{v,w\} \not< \{u,v\}$, then resetting $v$ with respect to $w$ preserves $L_{u,v}$. $N$ is *locally correctable* to $L$ if it is locally checkable for $L$ using $\mathcal{L}$ and has such an $f$; $\operatorname{height}(<)$ is the length of a longest chain in $<$.

Executions are timed: in every admissible timed execution every enabled node action occurs within time $c_0$ and every packet is delivered within time $c_1$ after it is sent, for known constants $c_0, c_1 > 0$; with unbounded delays no wall-clock bound is possible. If $N$ is locally correctable to $L$ using $\mathcal{L}$, $f$ and $<$, then there are an automaton $N^+$ for the same graph $G$ that may start in an arbitrary state, and constants $c$ and $\tilde c$ depending only on $c_0$ and $c_1$, such that $N^+$ stabilizes to the behaviours of $N(c)|L$ in time $\tilde c \cdot (\operatorname{height}(<) + 1)$: for every admissible timed execution of $N^+$, the projection of its behaviour onto the external actions of $N$ (that is, after erasing the snapshot, reset and scheduling actions added by the transformation) has a suffix, starting no later than time $\tilde c \cdot (\operatorname{height}(<) + 1)$, that is a behaviour of $N$ started in a state satisfying $L$ with node and link delays at most $c$. The term $+1$ covers the case of an empty edge order (for instance a graph with no edges), whose height is $0$. The theorem with this statement is the joint theorem of Varghese and Lynch in Varghese's thesis; the 1991 proceedings paper introduced the local checking and correction method.

## Expansion

The transformation adds to each edge a local snapshot and reset protocol run by the edge's leader $u$: $u$ repeatedly sends a numbered snapshot request to $v$, $v$ replies with its basic state, and if the recorded subsystem state violates $L_{u,v}$, $u$ runs a reset phase in which $v$ and then $u$ replace their basic states by $f(\cdot, \cdot)$. Requests and responses carry counters from a space of four numbers, which suffices over unit-storage links to match responses with requests within constant time from any initial state, and a simple stabilizing scheduler interleaves data packets with checking and correction phases so that the original protocol is delayed only by a constant factor. The proof shows that after constant time all phases are well formed, that a correct link subsystem stays correct unless a neighbouring edge lower in $<$ is reset, and hence, by induction along chains of $<$, that all link predicates hold after time proportional to $\operatorname{height}(<)$; a refinement mapping then shows that the resulting executions are those of $N(c)$ started in $L$.

Awerbuch, Patt-Shamir and Varghese introduced local checking and correction informally and used it to obtain a self-stabilizing end-to-end communication protocol and a self-stabilizing network reset protocol with bounded counters, in a model that separates catastrophic faults, after which no further such faults occur, from anticipated faults that may continue. Varghese's thesis gives the formal model and the theorem above; its Chapter 5, which contains the theorem, is joint work with Nancy Lynch, and the concepts of local checking and correction are joint work with Awerbuch and Patt-Shamir.

Key unstated prerequisites needed before this node is ready for formalization:

- Input/output automata with timing, unrestricted automata that may start in any state, and stabilization of behaviours within a time bound
- Unit-storage data links and network automata on a graph with a leader per edge
- Link subsystems, closed local predicates, local checkability, local reset functions and the height of a partial order
- The stabilizing local snapshot and reset protocol with bounded request numbers, and refinement mappings between timed automata

## Depends on

- [Asynchronous message-passing systems](../../distributed-execution-models/asynchronous-message-passing-systems.md)
- [Self-stabilization](../../local-distributed-algorithms/self-stabilization.md)

## Proof depends on

- [Asynchronous message-passing systems](../../distributed-execution-models/asynchronous-message-passing-systems.md)
- [Self-stabilization](../../local-distributed-algorithms/self-stabilization.md)

## Sources

- Baruch Awerbuch, Boaz Patt-Shamir and George Varghese, "Self-stabilization by local checking and correction", *Proceedings of the 32nd Annual Symposium on Foundations of Computer Science (FOCS 1991)*, 1991, pp. 268–277, [https://doi.org/10.1109/sfcs.1991.185378](https://doi.org/10.1109/sfcs.1991.185378) (the method of local checking and correction, the self-stabilizing end-to-end and reset protocols, as stated in the abstract).
- George Varghese, *Self-Stabilization by Local Checking and Correction*, PhD thesis, Massachusetts Institute of Technology, 1992; also MIT Laboratory for Computer Science Technical Report MIT/LCS/TR-583, [https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TR-583.pdf](https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TR-583.pdf) (Section 1.7, attribution; Definitions 3.2.3, 5.3.1–5.3.9 and 5.4.1–5.4.2; Theorem 5.4.3; Section 5.6, its proof).
