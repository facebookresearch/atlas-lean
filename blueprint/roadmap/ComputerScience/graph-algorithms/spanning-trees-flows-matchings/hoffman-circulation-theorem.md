# Hoffman's circulation theorem

Let $V$ and $E$ be finite sets of vertices and arcs, where each arc $e \in E$ runs from its tail $t(e) \in V$ to its head $h(e) \in V$; loops and parallel arcs are allowed. Let $d, c \colon E \to \mathbb{R}$ be bounds with $d \le c$. For $X \subseteq V$, let $\delta^{\mathrm{in}}(X)$ be the set of arcs with head in $X$ and tail outside $X$, let $\delta^{\mathrm{out}}(X)$ be the set of arcs with tail in $X$ and head outside $X$, and write $g(F) = \sum_{e \in F} g(e)$ for $g \colon E \to \mathbb{R}$ and $F \subseteq E$. A *circulation* is a map $f \colon E \to \mathbb{R}$ with $f(\delta^{\mathrm{in}}(\{v\})) = f(\delta^{\mathrm{out}}(\{v\}))$ for every vertex $v$.

**Theorem.** There is a circulation $f$ with $d \le f \le c$ if and only if $d(\delta^{\mathrm{in}}(X)) \le c(\delta^{\mathrm{out}}(X))$ for every $X \subseteq V$.

## Remarks

The source's claims beyond the statement above. With integer bounds on every arc, feasibility over the reals guarantees a circulation that respects the same bounds and is integer-valued on every arc (Schrijver, §4.5, Theorem 4.7, p. 70).

## Sources

- A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI and University of Amsterdam, 2017, <https://homepages.cwi.nl/~lex/files/dict.pdf>, §4.5, Theorems 4.6 and 4.7
