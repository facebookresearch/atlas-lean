# Unrolling synchronous processor rounds into a bounded-fan-in circuit

Start $N$ one-bit processors on $N$ supplied bits. Each of $D$ fixed directories routes at most
two old bits to each processor for one De Morgan operation. A single acyclic circuit with $ND$
internal gates and depth at most $D$ produces all final bits for every starting word. Circuit
wires implement communication; input wires are free, and the directory may vary between rounds.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §6.5.1, Theorem 6.24 and its proof, p. 110, <https://theory.cs.princeton.edu/complexity/book.pdf>. The text relates NC to efficient parallel computation by assigning processors to circuit nodes and unrolling parallel time into layers. For the fixed two-input directories here, the exact $ND$ binary-gate budget, depth bound and semantic equality are proved here, without claiming uniform generation.
