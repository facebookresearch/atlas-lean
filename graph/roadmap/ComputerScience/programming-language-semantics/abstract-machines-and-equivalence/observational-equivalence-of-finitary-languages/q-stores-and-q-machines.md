# Q-stores and Q-machines

Let $\Sigma$ be a finite alphabet and $\bot\notin\Sigma$ a dummy symbol. A *Q-store* is a finite sequence of entries with the indices $0,1,\dots,n$. Each entry has a symbol and two Boolean flags, *accessed* and *marked*. Entry $0$ has the symbol $\bot$, and the entries $1,\dots,n$ have symbols in $\Sigma$. The *empty* store has only entry $0$, which is accessed and not marked.

There are two operations:

- $\mathsf{ADD}(a)$, for $a\in\Sigma$, appends an entry with the symbol $a$ that is neither accessed nor marked.
- $\mathsf{FETCH}$ chooses indices $0\le j<i\le n$ such that entry $i$ is not accessed and entry $j$ is accessed and not marked. It returns the symbol of entry $i$, makes entry $i$ accessed and entry $j$ marked, and changes nothing else. If there are no such indices, it is not possible.

A *Q-machine* has the same data as a [queue machine](queue-machines-with-add-and-fetch-states.md): states $Q=Q_{\mathrm{add}}\sqcup Q_{\mathrm{fetch}}\sqcup F$, an initial state $q_0$, and maps $\delta_{\mathrm{add}}:Q_{\mathrm{add}}\to Q\times\Sigma$ and $\delta_{\mathrm{fetch}}:Q_{\mathrm{fetch}}\times\Sigma\to Q$. Its configurations are pairs of a state and a Q-store. In a state $q\in Q_{\mathrm{add}}$ with $\delta_{\mathrm{add}}(q)=(q',a)$ it performs $\mathsf{ADD}(a)$ and enters $q'$. In a state $q\in Q_{\mathrm{fetch}}$ it performs a $\mathsf{FETCH}$ and enters $\delta_{\mathrm{fetch}}(q,a)$, where $a$ is the returned symbol. In a state of $F$ there is no step. The machine *halts* if some finite run from $q_0$ with the empty store ends in a state of $F$ with every entry accessed.

In every store that is reached from the empty one, every marked entry is accessed, and exactly one entry is accessed and not marked. All entries after it are neither accessed nor marked.

## Depends on

- [Queue machines with add and fetch states](queue-machines-with-add-and-fetch-states.md), for the data of a machine

## Proof depends on

None.

## Expansion

Compare the definitions with Definitions 3 and 4 of the appendix cited below.

## Sources

- Conrad Cotton-Barratt, David Hopkins, Andrzej S. Murawski and C.-H. Luke Ong, *Fragments of ML Decidable by Nested Data Class Memory Automata*, FoSSaCS 2015, pp. 249–263; arXiv:1501.04511v1, Appendix C.1, “Q-Stores”, Definitions 3–4.
- The statement in the last paragraph is derived here.
