# Operation

The operations counted by the bottom-up scan, each of unit cost: `inspect` (look at a tree
slot), `readChild`, `readStart` (start-membership table), `readWeight` (weight table), `compare`,
`add`, `cons` (link a node onto a shared path tail), `pack` (build a record), `select` (choose
between two records), and `visit v` (record that node `v` is processed). A computation's trace
lists the operations it performs; it is specification instrumentation, erased when implementing
the algorithm.
