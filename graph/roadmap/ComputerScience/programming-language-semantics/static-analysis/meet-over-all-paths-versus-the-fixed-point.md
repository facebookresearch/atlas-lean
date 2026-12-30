# The meet-over-all-paths solution versus the fixed-point solution

Let $L$ be a lattice with no infinite strictly ascending or strictly descending chain, for example a lattice of finite height. Consider a forward dataflow analysis on a finite control-flow graph with an entry node $s$ that has no predecessors. Suppose every node is reachable from $s$. Each node $n$ has a monotone transfer function $f_n : L \to L$, and $\iota \in L$ is the input at the entry. Use the join ($\sqcup$) convention of [monotone frameworks](monotone-frameworks-and-the-worklist-algorithm.md), where larger means less precise.

Both of the following solutions exist:

- The **fixed-point solution** $\mathrm{MFP}$ is the pointwise least solution of $x_s = f_s(\iota)$ and $x_n = f_n\bigl(\bigsqcup_{p \to n} x_p\bigr)$ for $n \ne s$, computed by [work-list iteration](monotone-frameworks-and-the-worklist-algorithm.md).
- The **meet-over-all-paths solution** $\mathrm{MOP}(n)$ is the join, over all finite paths $s = n_0 \to n_1 \to \dots \to n_k = n$, of $f_{n_k}(\cdots f_{n_1}(f_{n_0}(\iota)) \cdots)$. Paths may revisit nodes, and the zero-edge path at $s$ has value $f_s(\iota)$.

The solutions satisfy:

1. $\mathrm{MOP}(n) \sqsubseteq \mathrm{MFP}(n)$ for every node $n$. The fixed-point solution is safe with respect to the path-based ideal but possibly less precise.
2. If every $f_n$ is *distributive*, $f_n(x \sqcup y) = f_n(x) \sqcup f_n(y)$, then $\mathrm{MOP}(n) = \mathrm{MFP}(n)$ for every node $n$.

In the dual convention on the same lattice, joins become meets and the dataflow solution is the greatest fixed point. Then $\mathrm{MFP}(n) \sqsubseteq \mathrm{MOP}(n)$ for every $n$, with equality if every transfer preserves binary meets.

## Remarks

The source's claims beyond the statement above. In “Example” (not read; unverified), Myers describes the transfer for [live-variables analysis](live-variables-analysis.md) as a [distributive gen/kill transfer](classical-dataflow-analyses/gen-kill-transfer-functions-are-distributive.md). It maps the set $\ell$ of variables live after $n$ to $\mathit{use}[n] \cup (\ell \setminus \mathit{def}[n])$, where $\mathit{use}[n]$ and $\mathit{def}[n]$ are the sets of variables read and defined at $n$, respectively. For a non-distributive analysis, see [constant propagation](../../computer-systems/compiler-optimization-and-polyhedral-analysis/kam-ullman-undecidability-of-meet-over-all-paths.md).

## Sources

- A. C. Myers, *The Meet-Over-Paths Criterion*, lecture notes for CS 4120, Cornell University, 2022, <https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/mop/index.html>: the dataflow and meet-over-paths solutions, equality under distributivity, the live-variables example and the non-distributive constant-propagation analysis.
- J. B. Kam and J. D. Ullman, "Monotone data flow analysis frameworks", *Acta Informatica* 7(3):305–317, 1977.
