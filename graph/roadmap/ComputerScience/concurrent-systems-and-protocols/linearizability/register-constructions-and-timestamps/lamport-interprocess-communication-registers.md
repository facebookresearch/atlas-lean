# Lamport's constructions of regular and single-reader atomic registers from safe bits

Starting from single-writer single-reader safe Boolean registers, Lamport builds multireader regular registers of any finite size and single-reader multivalued atomic registers, without waiting, and shows that an atomic register needs communication from reader to writer.

**Theorem (Lamport, 1986).** Every register has a specified initial value, regarded as written by an initial write preceding all operations, and the operations of each process are sequential (a process does not start an operation before its previous one returns). A single-writer register is *safe* if a read that overlaps no write returns the most recently written value (an overlapping read may return any value of the register's range), *regular* if in addition a read that overlaps writes returns either the value of the last write preceding it or one of the values being written, and *atomic* if there is a total order of all reads and writes that extends their real-time precedence order and in which every read returns the value of the most recent write preceding it in that order. For a single-writer regular register this is equivalent to the absence of new–old inversions: there are no two reads $r_1$ preceding $r_2$ in real time such that $r_2$ returns the value of a write that precedes the write whose value $r_1$ returns. The following constructions use no waiting: every read and write of the constructed register performs a bounded number of operations on the component registers.

1. An $m$-reader safe (respectively regular) $n$-valued register can be built from $m$ single-reader safe (respectively regular) $n$-valued registers, one per reader, all written by the writer.
2. A $2^n$-valued safe register can be built from $n$ safe Boolean registers.
3. A regular Boolean register can be built from a safe Boolean register: the writer writes only when the value changes.
4. An $n$-valued $m$-reader regular register can be built from $n-1$ Boolean $m$-reader regular registers, using a unary encoding written right to left and read left to right.
5. A single-reader $n$-valued atomic register can be built from a regular register with $2n(n+2)$ values, written by the writer and read by the reader, together with a regular Boolean register written by the reader and read by the writer.
6. There is no wait-free implementation of a single-writer single-reader atomic register with at least two values from finitely many regular registers, each with finitely many values, all of which are written only by the writer of the atomic register (the reader only reads them). For a one-valued atomic register the read can simply return the fixed value without using any component register, so the hypothesis of at least two values is needed.

Composing 1–5, single-reader $n$-valued atomic registers and $m$-reader $n$-valued regular registers can be built from single-writer single-reader safe Boolean registers. The construction of a multireader atomic register is left open in the paper.

## Expansion

Constructions 1–3 are immediate from the definitions. Construction 4 relies on the invariant that whenever the writer writes a zero there is a one to its right, so a reader scanning left to right finds a one written either by an overlapping write or by the last preceding write. Construction 5 writes, for each change of value from $\mu$ to $\nu$, the sequence $(\mu,\nu,1,\kappa), (\mu,\nu,2,\kappa), (\mu,\nu,3,\kappa)$, where the colour $\kappa$ differs from the reader's last echoed colour, and the reader decides between the old and the new value from the stage numbers and colours of its last two reads, so that two successive reads overlapping the same write never return the new value and then the old one. The impossibility result 6 is a pigeonhole argument: the writer's register passes infinitely often through some sequence of values $v_0, \dots, v_n$ while the atomic value changes from $0$ to $1$, and successive reads obtaining $v_n, \dots, v_0$ would force a read after a completed write of $0$ to return $1$.

The rigorous proofs use the formalism of Part I of the paper (system executions with a precedence relation and higher-level views) and the register axioms, including Proposition 5 of the report, which essentially states that a regular register is atomic if two successive reads that overlap the same write cannot obtain the new value and then the old one.

Key unstated prerequisites needed before this node is ready for formalization:

- System executions with precedence and can-affect relations, and higher-level views of operation executions (Part I of the paper)
- The safe, regular and atomic register conditions and the axioms relating them
- The correctness invariants of the unary regular construction and of the colour-and-stage atomic construction

## Depends on

- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Linearizability](../../shared-memory-objects/linearizability.md)

## Proof depends on

- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Linearizability](../../shared-memory-objects/linearizability.md)
- [Lamport's bakery over safe registers: first-come-first-served and starvation freedom](../../shared-memory-objects/shared-memory-synchronization/lamports-bakery-over-safe-registers-first-come-first-served-and-starvation-freed.md)

## Sources

- Leslie Lamport, "On interprocess communication. Part II: Algorithms", *Distributed Computing* 1(2), 1986, pp. 86–101, [https://doi.org/10.1007/bf01786228](https://doi.org/10.1007/bf01786228) (the register classes and Constructions 1–5).
- Leslie Lamport, *On Interprocess Communication*, Digital Equipment Corporation Systems Research Center report containing Parts I and II (December 25, 1985), author's copy, [https://lamport.azurewebsites.net/pubs/interprocess.pdf](https://lamport.azurewebsites.net/pubs/interprocess.pdf) (Section 4, the register classes; Section 5, Constructions 1–5 and the Theorem; Section 7, correctness proofs; Section 8, the open problem).
