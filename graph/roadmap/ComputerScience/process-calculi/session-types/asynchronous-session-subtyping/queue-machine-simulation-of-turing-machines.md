# Queue machines simulate Turing-machine acceptance

Use the deterministic Turing-machine model and the queue-machine acceptance convention in [Queue-machine acceptance](queue-machine-acceptance.md). Let $P$ be a Turing machine with finite input alphabet $\Sigma$. From its finite transition table one can effectively construct a queue machine $M_P$ with input alphabet $\Sigma$ such that, for every finite word $x\in\Sigma^*$, $M_P$ accepts $x$ if and only if $P$ accepts $x$.

## Depends on

- [Queue-machine acceptance](queue-machine-acceptance.md)

## Proof depends on

- [Queue-machine acceptance](queue-machine-acceptance.md) — the consume-and-append transition rule and the empty-queue acceptance test.

## Proof

Represent a tape configuration by a finite word of tape cells, with one cell tagged to mark the head. The represented interval contains the head and all nonblank cells. Keep the simulated state in the queue machine's finite control and end each represented word with the queue marker. A first pass converts the initial input into this representation, marking its first cell, or inserting a tagged blank cell for empty input.

One pass consumes the old representation through its marker and appends an updated representation. The finite control can hold back one cell until it reads the next. At the tagged cell it applies the simulated transition, writes the new symbol, and tags the predecessor, the rewritten cell, or the successor according to the head movement. If the required neighbor lies outside the current interval, the pass inserts a tagged blank at that end. For a move to the right, a flag in the finite control records that the next cell, or the blank inserted at the right boundary, must be tagged. The pass flushes any held cell and appends the marker when it consumes the old marker. All of these actions depend only on finite control data and the consumed symbol, so they give a finite, effectively constructible transition table.

Outside the accepting drain, the marker is either still in the queue or is appended by the same step that consumes it. Hence initialization and simulated steps cannot empty the queue. On a simulated accepting halt the queue machine drains the queue without appending symbols. On a simulated rejecting halt it instead keeps rotating the nonempty queue. Table entries not reached by the construction can reappend the consumed symbol. The resulting table is total, and the queue empties exactly on accepting runs of $P$.

## Sources

- Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, “Undecidability of asynchronous session subtyping,” *Information and Computation* 256 (2017), 300–320, <https://doi.org/10.1016/j.ic.2017.07.010>. [Open version, arXiv:1611.05026v3](https://arxiv.org/pdf/1611.05026v3), §3.2 (p. 12), the tape-configuration simulation and its acceptance equivalence.
