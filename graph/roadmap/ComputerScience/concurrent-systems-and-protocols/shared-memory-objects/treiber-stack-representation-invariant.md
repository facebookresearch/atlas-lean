# Representation invariant of the Treiber stack

Run the Treiber stack without node reuse. Keep an auxiliary sequence, initially
empty. At a successful push compare-and-swap, prepend the argument. At a
successful pop compare-and-swap, perform the sequential pop on the sequence.
Leave the sequence unchanged at every other step.

At the end of every finite execution prefix after initialization, following
next pointers from the shared head visits a finite chain of distinct allocated
nodes ending at null. Their data, in traversal order, form exactly the auxiliary
sequence. The empty chain starts at null. The assertion concerns the reachable
chain, not all allocated nodes.

## Depends on

- [The Treiber stack without node reuse](treiber-stack-without-node-reuse.md)
- [Atomic words with compare-and-swap](atomic-words-with-compare-and-swap.md)
- [Singly linked list node](../../data-structures/linear-structures/singly-linked-list/node.md)
- [Sequential specification of a stack with an empty result](stack-with-an-empty-result.md)

## Sources

- [V. Vafeiadis, *Shape-Value Abstraction for Verifying Linearizability*](https://people.mpi-sws.org/~viktor/papers/vmcai2009-shapevalue.pdf), VMCAI 2009, §2, Fig. 1, actions APush and APop and invariant $J$; §3, property 1: the auxiliary updates and the invariant relating the list segment to the sequence.
- [A. Gotsman, B. Cook, M. Parkinson and V. Vafeiadis, *Proving That Non-Blocking Algorithms Don't Block*](https://software.imdea.org/~gotsman/papers/lockfree-popl09.pdf), POPL 2009, §3, list segment definition and (3.1): the list shape and the heap outside it.
