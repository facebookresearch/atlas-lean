# Linearizability of the Treiber stack

For any fixed positive number of threads, every finite invocation and response
history of the initially empty Treiber stack with sequentially consistent
atomic words and no node reuse is linearizable against the sequential stack
specification with an empty result.

## Remarks

The source's claims beyond the statement above. Vafeiadis gives conditional
linearization points and checks them for this algorithm: a push, and a pop
that removes a node, take effect at their successful compare-and-swap on the
head; a pop returning the empty result takes effect at the read of the head
that obtained null (§2, Fig. 1, lines 16, 22 and 26; §3, properties 1 to 4;
§6, Table 1). Dongol and Derrick give the same points and note that the later
test of the local copy is not one for the empty case, since the head may be
non-null again by then (§2.1).

## Depends on

- [The Treiber stack without node reuse](treiber-stack-without-node-reuse.md)
- [Atomic words with compare-and-swap](atomic-words-with-compare-and-swap.md)
- [Sequential specification of a stack with an empty result](stack-with-an-empty-result.md)
- [Concurrent histories](concurrent-histories.md)
- [Well-formed concurrent event histories](concurrent-history-operations/well-formed.md)
- [Linearizability](linearizability.md)

## Proof depends on

- [Representation invariant of the Treiber stack](treiber-stack-representation-invariant.md)

## Sources

- [V. Vafeiadis, *Shape-Value Abstraction for Verifying Linearizability*](https://people.mpi-sws.org/~viktor/papers/vmcai2009-shapevalue.pdf), VMCAI 2009, §§1–3, Fig. 1, lines 16, 22 and 26, and §6, Table 1, Treiber row: verification for an unbounded number of threads, the three conditional points and agreement of results.
- [M. P. Herlihy and J. M. Wing, *Linearizability: A Correctness Condition for Concurrent Objects*](https://cs.brown.edu/~mph/HerlihyW90/p463-herlihy.pdf), ACM TOPLAS 12(3), 1990, §§2.1–2.2, pp. 467–469: histories and the definition of linearizability.
- [G. Sela, M. Herlihy and E. Petrank, *Brief Announcement: Linearizability: A Typo*](https://www.cs.technion.ac.il/~erez/Papers/linearizability-podc21.pdf), PODC 2021, §1 and Definition 4.1: the amended order condition on the completed extension, and the original condition read as a typo for it.
- [B. Dongol and J. Derrick, *Verifying linearizability: A comparative survey*](https://bura.brunel.ac.uk/bitstream/2438/11530/1/Fulltext.pdf), author manuscript of *Verifying Linearisability: A Comparative Survey*, ACM Computing Surveys 48(2), 2015, §2.1: linearization points of the Treiber stack.
