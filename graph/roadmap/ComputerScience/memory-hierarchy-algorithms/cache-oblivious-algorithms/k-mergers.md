# k-mergers

For $h \ge 0$ let $k_0 = 2$ and $k_{h+1} = k_h^2$, so that $k_h = 2^{2^h}$, and let $b_h = k_h^3$. Only these arities are defined: no rounding or padding convention is given for others. For records from a linearly ordered type $\alpha$, the *$k_h$-merger* is the following recursive procedure with persistent internal state. One call takes the current state and $k_h$ finite input streams, lists over $\alpha$ with the unconsumed front first. It returns a list of output records, a new state and the residual input streams, and a subsequent call takes the returned state and streams. The procedure has no cache or memory parameter.

- **Height $0$, $k = 2$.** There is no internal state. A call merges the two streams directly and emits at most $8 = 2^3$ records. While both streams are nonempty it emits the smaller front record, that of the first stream on a tie. Once one stream is empty it emits the front of the other until $8$ records have been emitted in all. It returns the two unconsumed suffixes. No sentinel is used, so on finite inputs a call can emit fewer than $8$ records.
- **Height $h+1$, $k = k_{h+1}$, with $\sqrt k = k_h$.** The state consists of the states of $k_h$ *left* $k_h$-mergers $L_0, \dots, L_{k_h - 1}$, of one *right* $k_h$-merger $R$, and of $k_h$ buffers. Left merger $L_i$ reads the $k_h$ input streams $i k_h, \dots, i k_h + k_h - 1$, and buffer $i$ receives its output. Each buffer is a circular queue over $2 b_h = 2 k^{3/2}$ slots: it records a front offset and its records in FIFO order. A call makes $b_h = k^{3/2}$ steps. In each step, every buffer holding fewer than $b_h$ records is refilled by one call of its left merger, whose output is appended to that buffer, and then $R$ is called once with the $k_h$ buffer contents as its input streams. The step's output is the output of $R$. What $R$ leaves unread stays in its buffer, whose front offset advances, modulo $2 b_h$, by the number of records read. The call's output is the concatenation of the outputs of its $b_h$ steps.

In the initial state every buffer, at every level of the recursion, is empty with front offset $0$.

## Remarks

The source's claims beyond the statement above.

- The invariant: starting from empty internal buffers and passing the returned state and stream suffixes to the next call, each call on sorted inputs returns the next $\min(k^3, m)$ records of their merge, where $m$ is the number of records left. It is stated on [Successive batches of a k-merger](invoke-eq-take-drop-merge-sort.md).
- No call emits more than $k^3$ records: [Invoke length le](invoke-length-le.md).
- A refill keeps a buffer within its $2k^{3/2}$ slots when it held at most $2k^{3/2}$ records and the left call emits at most $k^{3/2}$: [Supply fits](supply-fits.md).
- The merger is laid out recursively in contiguous memory: [A k-merger fits in quadratic space](a-k-merger-fits-in-quadratic-space.md).
- Its cost in the [ideal-cache model](the-ideal-cache-model.md): [Cache complexity of a k-merger](cache-complexity-of-a-k-merger.md).

## Sources

- M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran, "Cache-oblivious algorithms", *Proceedings of the 40th Annual Symposium on Foundations of Computer Science*, 1999, Section 4 (the invariant of a $k$-merger, its recursive construction and Figure 3).
