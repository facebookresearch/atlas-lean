# Integral flows with prescribed net inflows

This page considers flows in a finite directed graph that stay within integer lower and upper bounds on the arcs and have integer prescribed net inflows at the vertices. It asks whether the existence of such a flow guarantees one whose values are all integers.

Let $D = (V, A)$ be a finite directed graph with real bounds $d \le c$ on the arcs. That is, $d, c : A \to \mathbb{R}$ are functions with $d(a) \le c(a)$ for every arc $a \in A$. For a vertex $v$, $\delta^{\mathrm{in}}(v)$ is the set of arcs with head $v$ and tail different from $v$, and $\delta^{\mathrm{out}}(v)$ is the set of arcs with tail $v$ and head different from $v$. For a function $g : A \to \mathbb{R}$ and a set $B \subseteq A$, $g(B) = \sum_{a \in B} g(a)$. A flow is a function $f : A \to \mathbb{R}$, and $d \le f \le c$ means $d(a) \le f(a) \le c(a)$ for every arc $a \in A$. The prescribed net inflows are real numbers $b_v$, one for each $v \in V$. The data are integral when $d$, $c$ and all $b_v$ are integers, and a flow is integral when all its values are integers.

**Theorem.** Let $D = (V, A)$ be a finite directed graph with real bounds $d \le c$ on the arcs, and let prescribed net inflows $b_v$ satisfy $\sum_v b_v = 0$. If a flow with $d \le f \le c$ and $f(\delta^{\mathrm{in}}(v)) - f(\delta^{\mathrm{out}}(v)) = b_v$ for every $v \in V$ exists, then such a flow exists with an integral flow for integral data: when $d$, $c$ and all $b_v$ are integers, there is an integral flow with these properties.

This follows by adding one vertex $r$ and, for each $v$, an arc from $v$ to $r$ with both bounds $b_v$ when $b_v \ge 0$ and an arc from $r$ to $v$ with both bounds $-b_v$ when $b_v < 0$. (With net outflows, replace $b$ by $-b$.)

## Sources

- A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI and University of Amsterdam, 2017, <https://homepages.cwi.nl/~lex/files/dict.pdf>, §4.5
