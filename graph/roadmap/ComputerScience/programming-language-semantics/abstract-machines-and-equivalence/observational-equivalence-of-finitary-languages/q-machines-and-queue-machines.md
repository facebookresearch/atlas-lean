# A Q-machine halts exactly when its queue machine halts with an empty queue

The data $Q=Q_{\mathrm{add}}\sqcup Q_{\mathrm{fetch}}\sqcup F$, $q_0$, $\delta_{\mathrm{add}}$, $\delta_{\mathrm{fetch}}$ over a finite alphabet $\Sigma$ define a [Q-machine](q-stores-and-q-machines.md) and a [queue machine](queue-machines-with-add-and-fetch-states.md).

**Statement.** The Q-machine halts, that is, some run from $q_0$ with the empty Q-store reaches a final state with every entry accessed, if and only if the queue machine halts with an empty queue.

A fetch of the Q-machine may pass over entries of the store. An entry that is passed over is never accessed later, so in a halting run every fetch takes the oldest entry that is not yet accessed.

## Depends on

- [Queue machines with add and fetch states](queue-machines-with-add-and-fetch-states.md)
- [Q-stores and Q-machines](q-stores-and-q-machines.md)

## Proof depends on

None.

## Expansion

Compare the statement with the remark on queues in the appendix cited below.

## Sources

- Conrad Cotton-Barratt, David Hopkins, Andrzej S. Murawski and C.-H. Luke Ong, *Fragments of ML Decidable by Nested Data Class Memory Automata*, FoSSaCS 2015, pp. 249–263; arXiv:1501.04511v1, Appendix C.1, “Q-Stores”: background, for the Q-stores and the Q-machines.
- The statement and its proof are derived here.
