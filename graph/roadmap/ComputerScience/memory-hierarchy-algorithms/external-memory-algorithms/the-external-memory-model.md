# The external-memory model

The external-memory (I/O) model of Aggarwal and Vitter, in its single-disk form, counts the block transfers between a small internal memory and a disk; internal computation is free. A *configuration* consists of natural numbers $N$ (the number of records of the file), $M$ (the number of internal memory slots) and $B$ (the width of a transfer window) with $0 < B \le M < N$. Records are opaque, indivisible values.

**Stores.** The stores consist of $M$ internal slots, indexed $0, \dots, M - 1$, and disk slots at the addresses $0, 1, 2, \dots$, with no bound on the disk; each slot is empty or holds one record.

**Windows.** A transfer window consists of a base address $b \in \mathbb N$ and a number $k$ of lanes; lane $i$ pairs an offset $o_i < B$, standing for the disk address $b + o_i$, with an internal slot $r_i$, distinct lanes having distinct offsets and distinct internal slots. Thus the lanes select any subset of the $B$ consecutive addresses $b, \dots, b + B - 1$, not necessarily consecutive themselves, with one distinct internal slot per selected address, in any order; the base need not be aligned to a multiple of $B$, and $k = 0$ is allowed.

**Steps.** From stores $s$, one step leads to stores $t$ as follows.

- An *internal step* leaves the disk unchanged, and every record in an internal slot of $t$ was already in some internal slot of $s$: it may discard, rearrange or duplicate resident records, but cannot create one.
- An *input* through a window, erasing or not: for each lane $i$, internal slot $r_i$ of $t$ receives the content of disk address $b + o_i$ of $s$, and that disk slot is emptied if erasing and unchanged otherwise; all other slots of both stores are unchanged.
- An *output* through a window, erasing or not: for each lane $i$, disk address $b + o_i$ of $t$ receives the content of internal slot $r_i$ of $s$, and that internal slot is emptied if erasing and unchanged otherwise; all other slots of both stores are unchanged.

An input or output copies the whole content of each selected source slot, an empty slot included, and may overwrite a nonempty destination; erasing clears only the selected sources. A transfer with $k = 0$ leaves both stores unchanged.

**Runs and cost.** A *run with $n$ I/Os* from stores $s$ to stores $t$ is a finite sequence of steps leading from $s$ to $t$ in which exactly $n$ steps are inputs or outputs; internal steps are not counted, a transfer with $k = 0$ still counts as one I/O, and the empty run has $0$ I/Os. The cost of a computation is its number of I/Os.

## Related topics

- [I/O complexity of sorting indivisible records on one disk](sorting-io-bounds.md)

## Sources

- A. Aggarwal and J. S. Vitter, "The input/output complexity of sorting and related problems", *Communications of the ACM* 31(9):1116–1127, 1988, Sections 1 and 2 and Theorem 3.1 with $P = 1$
