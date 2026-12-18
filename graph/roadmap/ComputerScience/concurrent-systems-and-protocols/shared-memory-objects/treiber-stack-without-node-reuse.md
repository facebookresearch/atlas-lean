# The Treiber stack without node reuse

After initialization, a fixed positive number of threads share a stack through
push and pop calls. Each thread has at most one outstanding call. The shared
word $T$ is the head pointer, initially null. Each singly linked list node
has a data word and a next pointer.

Use sequentially consistent atomic word accesses. Allocation is always enabled
and succeeds in one step, returning a fresh node from an unbounded supply of
node identities. Popped nodes remain allocated and readable; their addresses
are never recycled. The model has no explicit reclamation step.

- **Push** allocates one node $x$ and stores the argument in its data field.
  Each attempt reads $T$ into a local variable $t$, writes $t$ to the next field
  of $x$ and uses compare-and-swap to change $T$ from $t$ to $x$. Success ends
  the call. On failure the thread repeats the attempt with the same $x$.
- **Pop** reads $T$ into $t$. A null read leads to the distinguished empty
  result. Otherwise the thread reads the next pointer of $t$ into $u$ and
  attempts to change $T$ from $t$ to $u$ by compare-and-swap. On failure it
  starts again by reading $T$. On success it reads and returns the data of $t$.

## Depends on

- [Atomic words with compare-and-swap](atomic-words-with-compare-and-swap.md)
- [Singly linked list node](../../data-structures/linear-structures/singly-linked-list/node.md)
- [Sequential specification of a stack with an empty result](stack-with-an-empty-result.md)
- [Well-formed concurrent event histories](concurrent-history-operations/well-formed.md)

## Sources

- [V. Vafeiadis, *Shape-Value Abstraction for Verifying Linearizability*](https://people.mpi-sws.org/~viktor/papers/vmcai2009-shapevalue.pdf), VMCAI 2009, §§1–2, Fig. 1 and the ABA example: interleaving, code and the danger of reusing a removed node's address.
- [A. Gotsman, B. Cook, M. Parkinson and V. Vafeiadis, *Proving That Non-Blocking Algorithms Don't Block*](https://software.imdea.org/~gotsman/papers/lockfree-popl09.pdf), POPL 2009, §2, Fig. 1 and client $C(m)$; §3, Fig. 4, the primitive allocation command and the Pop action; §6.1, Definitions 2–3 and the translation of commands to transitions: threads, the unbounded location space, single-step allocation and retention of removed nodes.
- Algorithm credit as cited by Vafeiadis, reference 12: R. K. Treiber, *Systems Programming: Coping with Parallelism*, IBM Almaden Research Center, Technical Report RJ 5118, 1986 (not read; unverified).
- Background on concurrent stacks: M. Herlihy and N. Shavit, *The Art of Multiprocessor Programming*, revised reprint, Morgan Kaufmann, 2012 (not read; unverified).
