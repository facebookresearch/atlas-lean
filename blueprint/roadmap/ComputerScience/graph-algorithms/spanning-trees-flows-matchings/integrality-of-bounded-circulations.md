# Integrality of bounded circulations

This page considers circulations in a finite directed graph whose arcs carry integer lower and upper bounds. It asks whether the existence of some circulation within those bounds guarantees one whose values are all integers.

Let $D = (V, A)$ be a finite directed graph with real bounds $d \le c$ on the arcs. That is, $d, c : A \to \mathbb{R}$ are functions with $d(a) \le c(a)$ for every arc $a \in A$. For a vertex $v$, $\delta^{\mathrm{in}}(v)$ is the set of arcs with head $v$ and tail different from $v$, and $\delta^{\mathrm{out}}(v)$ is the set of arcs with tail $v$ and head different from $v$. For a function $g : A \to \mathbb{R}$ and a set $B \subseteq A$, $g(B) = \sum_{a \in B} g(a)$. A circulation is a function $f : A \to \mathbb{R}$ with $f(\delta^{\mathrm{in}}(v)) = f(\delta^{\mathrm{out}}(v))$ for every vertex $v \in V$. The notation $d \le f \le c$ means $d(a) \le f(a) \le c(a)$ for every arc $a \in A$. A function on $A$ is integral when all its values are integers.

**Theorem.** Consider circulations $f$ on $D$ with $d \le f \le c$: if $d$ and $c$ are integral and such a circulation exists, an integral one exists.

## Sources

- A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI and University of Amsterdam, 2017, <https://homepages.cwi.nl/~lex/files/dict.pdf>, §4.5, Theorem 4.7
