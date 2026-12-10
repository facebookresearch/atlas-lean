# Composition of representation relations

This page concerns representation relations of functions on the subsets of a finite set. It asks how the relational composition of two such graphs, read back as a function, relates to the composition of the functions they represent.

Let $D$ be a finite set and $0 \notin D$ a new element. For a function $f : 2^D \to 2^D$, its *representation relation* is

$$R_f = \{(0, 0)\} \cup \{(0, y) \mid y \in f(\emptyset)\} \cup \{(x, y) \mid y \in f(\{x\}),\ y \notin f(\emptyset)\} \subseteq (D \cup \{0\}) \times (D \cup \{0\}),$$

a bipartite graph with at most $(|D| + 1)^2$ edges. A relation $R$ on $D \cup \{0\}$ is *interpreted* as the function

$$[\![R]\!](X) = \bigl(\{y \mid \exists x \in X.\ (x, y) \in R\} \cup \{y \mid (0, y) \in R\}\bigr) \setminus \{0\}.$$

Write $R_f ; R_g$ for relational composition, that is, with $S = D \cup \{0\}$,

$$R_f ; R_g = \{(x, y) \in S \times S \mid \exists z \in S.\ (x, z) \in R_f \text{ and } (z, y) \in R_g\},$$

and write $g \circ f$ for the function $X \mapsto g(f(X))$. Call $f$ *distributive* if $f(X \cup Y) = f(X) \cup f(Y)$ for all $X, Y \subseteq D$.

**Theorem.** For all distributive $f, g : 2^D \to 2^D$, $[\![R_f ; R_g]\!] = g \circ f$.

## Sources

- T. Reps, S. Horwitz and M. Sagiv, "Precise interprocedural dataflow analysis via graph reachability", *Conference Record of the 22nd ACM Symposium on Principles of Programming Languages (POPL 1995)*, <https://research.cs.wisc.edu/wpis/papers/popl95.pdf>: Section 3.1, Theorem 3.5.
- A. Møller and M. I. Schwartzbach, *Static Program Analysis*, lecture notes, Aarhus University, version of October 15, 2026, <https://cs.au.dk/~amoeller/spa/>: Section 9.3.
