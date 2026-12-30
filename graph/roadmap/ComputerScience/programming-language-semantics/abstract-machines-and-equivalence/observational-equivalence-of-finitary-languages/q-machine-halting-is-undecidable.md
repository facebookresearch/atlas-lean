# The halting problem for Q-machines is undecidable

A Q-store has entries indexed from $0$ to $n$, each with a symbol and two Boolean flags, accessed and marked. The empty store has only entry $0$, which contains a dummy symbol and is accessed but unmarked. Symbols added to the store come from a finite alphabet $\Sigma$. The store has two operations:

- $\mathsf{ADD}(a)$ appends a new unaccessed, unmarked entry with symbol $a \in \Sigma$.
- $\mathsf{FETCH}$ chooses indices $0 \le j < i \le n$ nondeterministically, with entry $i$ unaccessed and entry $j$ accessed but unmarked. It returns the symbol at $i$, sets the accessed flag at $i$ and the marked flag at $j$, and leaves the other fields unchanged. There is no successful fetch if no such pair exists.

A Q-machine has a finite state set partitioned as $Q = Q_{\mathrm{add}} \sqcup Q_{\mathrm{fetch}} \sqcup F$ and an initial state $q_0 \in Q$. Its transition functions are $\delta_{\mathrm{add}} : Q_{\mathrm{add}} \to Q \times \Sigma$ and $\delta_{\mathrm{fetch}} : Q_{\mathrm{fetch}} \times \Sigma \to Q$. In an add state $q$, if $\delta_{\mathrm{add}}(q) = (q',a)$ it appends $a$ and enters $q'$. In a fetch state $q$, if a fetch returns $a$ it enters $\delta_{\mathrm{fetch}}(q,a)$. The states in $F$ are final.

A Q-machine halts if some finite run from $q_0$ with an empty store reaches a state in $F$ with every entry accessed. There is no algorithm that decides, given a Q-machine, whether it halts.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Q-stores and Q-machines](q-stores-and-q-machines.md)

## Proof depends on

- [A Q-machine halts exactly when its queue machine halts with an empty queue](q-machines-and-queue-machines.md)
- [Halting of queue machines with an empty queue is undecidable](halting-with-an-empty-queue-is-undecidable.md)

## Sources

- Conrad Cotton-Barratt, David Hopkins, Andrzej S. Murawski and C.-H. Luke Ong, *Fragments of ML Decidable by Nested Data Class Memory Automata*, FoSSaCS 2015, pp. 249–263; arXiv:1501.04511v1, Appendix C.1, “Q-Stores”, Definitions 3–4 and the halting result following Definition 4, read 22 December 2026.
