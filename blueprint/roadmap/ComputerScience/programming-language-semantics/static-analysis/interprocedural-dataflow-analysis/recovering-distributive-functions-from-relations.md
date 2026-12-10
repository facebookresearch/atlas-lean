# Recovering distributive functions from relations

This page concerns representation relations, which encode a function on the subsets of a finite set as a bipartite graph. It asks when reading that graph back as a function returns the function it was built from.

Let $D$ be a finite set and $0 \notin D$ a new element. For a function $f : 2^D \to 2^D$, its *representation relation* is

$$R_f = \{(0, 0)\} \cup \{(0, y) \mid y \in f(\emptyset)\} \cup \{(x, y) \mid y \in f(\{x\}),\ y \notin f(\emptyset)\} \subseteq (D \cup \{0\}) \times (D \cup \{0\}),$$

a bipartite graph with at most $(|D| + 1)^2$ edges. A relation $R$ on $D \cup \{0\}$ is *interpreted* as the function

$$[\![R]\!](X) = \bigl(\{y \mid \exists x \in X.\ (x, y) \in R\} \cup \{y \mid (0, y) \in R\}\bigr) \setminus \{0\}.$$

Call $f$ *distributive* if $f(X \cup Y) = f(X) \cup f(Y)$ for all $X, Y \subseteq D$. A problem whose meet is intersection is first complemented.

**Theorem.** If $f$ is distributive, $[\![R_f]\!] = f$.

Preservation of intersections does not suffice: on $D = \{a, b\}$, the function with $f(D) = \{a\}$ and $f(X) = \emptyset$ for $X \ne D$ preserves binary intersections, but $[\![R_f]\!](D) = \emptyset$.

Distributivity is what lets $f$ be recovered from its values on $\emptyset$ and on singletons: $f(X) = f(\emptyset) \cup \bigcup_{x \in X} f(\{x\})$.

## Sources

- T. Reps, S. Horwitz and M. Sagiv, "Precise interprocedural dataflow analysis via graph reachability", *Conference Record of the 22nd ACM Symposium on Principles of Programming Languages (POPL 1995)*, <https://research.cs.wisc.edu/wpis/papers/popl95.pdf>: Section 3.1, Theorem 3.3.
- A. Møller and M. I. Schwartzbach, *Static Program Analysis*, lecture notes, Aarhus University, version of October 15, 2026, <https://cs.au.dk/~amoeller/spa/>: Section 9.3.
