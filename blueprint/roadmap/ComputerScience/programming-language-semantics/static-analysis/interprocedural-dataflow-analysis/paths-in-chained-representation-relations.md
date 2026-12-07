# Paths in chained representation relations

This page concerns a sequence of functions on the subsets of a finite set, each encoded as a representation relation. It asks how membership in the value of their composite can be read off paths in the layered graph obtained by chaining these relations.

Let $D$ be a finite set and $0 \notin D$ a new element. For a function $f : 2^D \to 2^D$, its *representation relation* is

$$R_f = \{(0, 0)\} \cup \{(0, y) \mid y \in f(\emptyset)\} \cup \{(x, y) \mid y \in f(\{x\}),\ y \notin f(\emptyset)\} \subseteq (D \cup \{0\}) \times (D \cup \{0\}),$$

a bipartite graph with at most $(|D| + 1)^2$ edges. Call $f$ *distributive* if $f(X \cup Y) = f(X) \cup f(Y)$ for all $X, Y \subseteq D$.

Let $f_1, \dots, f_k : 2^D \to 2^D$, let $f_k \circ \dots \circ f_1$ be the function $X \mapsto f_k(\dots f_1(X) \dots)$, and let $X \subseteq D$. The graph obtained by chaining $R_{f_1}, \dots, R_{f_k}$ has $k + 1$ layers, numbered $0$ to $k$, each a copy of $D \cup \{0\}$. It has an edge from $x$ in layer $i - 1$ to $y$ in layer $i$ whenever $(x, y) \in R_{f_i}$. The first layer is layer $0$ and the last is layer $k$.

**Theorem.** Any composite $f_k \circ \dots \circ f_1$ of distributive functions is represented by paths in the graph obtained by chaining $R_{f_1}, \dots, R_{f_k}$: for $y \in D$, $y \in (f_k \circ \dots \circ f_1)(X)$ if and only if there is a path from a node of $X \cup \{0\}$ in the first layer to $y$ in the last.

## Sources

- T. Reps, S. Horwitz and M. Sagiv, "Precise interprocedural dataflow analysis via graph reachability", *Conference Record of the 22nd ACM Symposium on Principles of Programming Languages (POPL 1995)*, <https://research.cs.wisc.edu/wpis/papers/popl95.pdf>: Section 3.1, Corollary 3.6.
- A. Møller and M. I. Schwartzbach, *Static Program Analysis*, lecture notes, Aarhus University, version of October 15, 2026, <https://cs.au.dk/~amoeller/spa/>: Section 9.3.
