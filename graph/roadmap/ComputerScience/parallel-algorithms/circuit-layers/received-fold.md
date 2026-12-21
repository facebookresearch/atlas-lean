# A charged round uses precisely the subscribed previous bits

For arbitrary processor indices, fixed directories, and fixed latency $L$, the result at a chosen
processor is obtained by folding the directories in order. In each round the gate takes its
arguments from the preceding snapshot, never from a partial update of the current one.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §6.5.1, Theorem 6.24 and its proof, p. 110, <https://theory.cs.princeton.edu/complexity/book.pdf>. The text relates NC to efficient parallel computation by assigning processors to circuit nodes and unrolling parallel time into layers. The exact fold of charged synchronous rounds with old-snapshot reads is proved here.
