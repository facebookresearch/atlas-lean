# Hoffman's circulation theorem

This page asks when a finite directed graph with a lower and an upper bound on each arc admits a circulation that respects those bounds. The criterion compares the bounds on the arcs entering and leaving each set of vertices.

Let $D = (V, A)$ be a finite directed graph with real bounds $d \le c$ on the arcs. That is, $d, c : A \to \mathbb{R}$ are functions with $d(a) \le c(a)$ for every arc $a \in A$. For $U \subseteq V$, $\delta^{\mathrm{in}}(U)$ is the set of arcs with head in $U$ and tail outside $U$, and $\delta^{\mathrm{out}}(U)$ is the set of arcs with tail in $U$ and head outside $U$. For a vertex $v$, $\delta^{\mathrm{in}}(v)$ and $\delta^{\mathrm{out}}(v)$ stand for $\delta^{\mathrm{in}}(\{v\})$ and $\delta^{\mathrm{out}}(\{v\})$. For a function $g : A \to \mathbb{R}$ and a set $B \subseteq A$, $g(B) = \sum_{a \in B} g(a)$. A circulation is a function $f : A \to \mathbb{R}$ with $f(\delta^{\mathrm{in}}(v)) = f(\delta^{\mathrm{out}}(v))$ for every vertex $v \in V$. The notation $d \le f \le c$ means $d(a) \le f(a) \le c(a)$ for every arc $a \in A$.

**Theorem.** Let $D = (V, A)$ be a finite directed graph with real bounds $d \le c$ on the arcs. There is a circulation $f$ with $d \le f \le c$ if and only if $d(\delta^{\mathrm{in}}(U)) \le c(\delta^{\mathrm{out}}(U))$ for every $U \subseteq V$.

## Sources

- A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI and University of Amsterdam, 2017, <https://homepages.cwi.nl/~lex/files/dict.pdf>, §4.5, Theorem 4.6
