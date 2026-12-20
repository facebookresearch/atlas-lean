# Parallel evaluation of an acyclic bounded-fan-in circuit

For a De Morgan circuit with $n$ input wires, $g$ internal gates and output depth $D$, configure
$n+g$ one-bit processors, one per input or gate. Input processors retain their bits; the others
start at zero. The compiled list has exactly $D$ rounds. With simultaneous multicast latency
$L=\lceil\log_2(n+g)\rceil$ every output agrees after $(L+2)D$ ticks for every input. Preparation
of the directories is outside the per-input clock; no uniformity of a circuit family is assumed.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §6.5.1, Theorem 6.24 and its proof, p. 110, <https://theory.cs.princeton.edu/complexity/book.pdf>. The text relates NC to efficient parallel computation by assigning processors to circuit nodes and unrolling parallel time into layers. The exact $n+g$-processor fixed-description construction and $(\lceil\log_2(n+g)\rceil+2)D$ post-setup clock are proved here; no logspace generator is supplied.
