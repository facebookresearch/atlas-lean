# C11 candidate executions and well-formed witnesses

Choose three binary relations on the event set $E$ of a C11 execution $X$.
They form a witness $w=(\mathit{rf},\mathit{mo},S)$, and $(X,w)$ is a
*candidate execution*. It is *well formed* exactly when all three requirements
hold:

- **Reads-from.** Every edge of $\mathit{rf}$ goes from a write to a read of the
  same location, with the value written equal to the value read. Each read has
  exactly one incoming edge.
- **Modification order.** $\mathit{mo}$ is the union, over atomic locations, of
  a strict total order on the writes to each such location, including its
  initial write.
- **SC order.** $S$ is a single strict total order on all events tagged
  $\mathrm{SC}$, including SC fences, with no other edges.

Here reads and writes include the respective roles of an RMW. The strict order on
an empty or singleton set has no pairs.

## Depends on

- [C11 executions and event labels](c11-executions.md)
- [Strict total order](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)

## Sources

- M. Batty, A. F. Donaldson and J. Wickerson, [*Overhauling SC Atomics in C11 and OpenCL*](https://johnwickerson.github.io/papers/openclmm.pdf), POPL 2016, authors' copy dated 2015-11-04, §2.2, Definitions 4–7, pp. 3–4 (events, witness and all three well-formedness conditions).
- M. Batty, S. Owens, S. Sarkar, P. Sewell and T. Weber, [*Mathematizing C++ Concurrency*](https://www.cl.cam.ac.uk/~pes20/cpp/popl085ap-sewell.pdf), POPL 2011, authors' Cambridge copy, §2 opening and §2.5 (the execution and witness split in the earlier C++0x model, not the C11 well-formedness tests here).
- Original reference for that framework: M. Batty, S. Owens, S. Sarkar, P. Sewell and T. Weber, [*Mathematizing C++ Concurrency*](https://doi.org/10.1145/1926385.1926394), ACM POPL 2011, pp. 55–66 (not read; unverified).
