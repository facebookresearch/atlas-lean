# The meet-over-all-paths solution versus the fixed-point solution

Let $L$ be a lattice whose strict order is well-founded in both directions, and consider a forward dataflow analysis on a finite control-flow graph with an entry node $s$ that has no predecessors. Each node $n$ has a monotone transfer function $f_n : L \to L$, and $\iota \in L$ is the value at the entry. Write in the join ($\sqcup$) convention of [monotone frameworks](monotone-frameworks-and-the-worklist-algorithm.md).

- The **fixed-point solution** $\mathrm{MFP}$ is the least solution of $x_s = f_s(\iota)$ and $x_n = f_n\bigl(\bigsqcup_{p \to n} x_p\bigr)$ for $n \ne s$.
- The **meet-over-all-paths solution** $\mathrm{MOP}(n)$ is the join, over all paths $s = n_0 \to n_1 \to \dots \to n_k = n$, of $f_{n_k}(\cdots f_{n_1}(f_{n_0}(\iota)) \cdots)$.

Suppose every node is reachable from $s$.

1. $\mathrm{MOP}(n) \sqsubseteq \mathrm{MFP}(n)$ for every node $n$.
2. If every $f_n$ is *distributive*, $f_n(x \sqcup y) = f_n(x) \sqcup f_n(y)$, then $\mathrm{MOP}(n) = \mathrm{MFP}(n)$ for every node $n$.

## Expansion

Statement prerequisites:

- [Monotone frameworks and the work-list algorithm](monotone-frameworks-and-the-worklist-algorithm.md)

## Sources

- A. C. Myers, *The Meet-Over-Paths Criterion*, lecture notes for CS 4120, Cornell University, 2022, <https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/mop/index.html>: the dataflow and meet-over-paths solutions, equality under distributivity, the live-variables example and the non-distributive constant-propagation analysis.
- J. B. Kam and J. D. Ullman, "Monotone data flow analysis frameworks", *Acta Informatica* 7(3):305–317, 1977.
