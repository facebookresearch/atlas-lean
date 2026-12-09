# Feasible flows with prescribed net inflows

This page asks when a finite directed graph with a lower and an upper bound on each arc admits a flow within those bounds that has a prescribed net inflow at every vertex. The criterion compares the prescribed inflows of each vertex set with the bounds on its boundary arcs.

Let $D = (V, A)$ be a finite directed graph with real bounds $d \le c$ on the arcs. That is, $d, c : A \to \mathbb{R}$ are functions with $d(a) \le c(a)$ for every arc $a \in A$. For $S \subseteq V$, $\delta^{\mathrm{in}}(S)$ is the set of arcs with head in $S$ and tail outside $S$, and $\delta^{\mathrm{out}}(S)$ is the set of arcs with tail in $S$ and head outside $S$. For a vertex $v$, $\delta^{\mathrm{in}}(v)$ and $\delta^{\mathrm{out}}(v)$ stand for $\delta^{\mathrm{in}}(\{v\})$ and $\delta^{\mathrm{out}}(\{v\})$. For a function $g : A \to \mathbb{R}$ and a set $B \subseteq A$, $g(B) = \sum_{a \in B} g(a)$. A flow is a function $f : A \to \mathbb{R}$, and $d \le f \le c$ means $d(a) \le f(a) \le c(a)$ for every arc $a \in A$. The prescribed net inflows are real numbers $b_v$, one for each $v \in V$. For $S \subseteq V$, $b(S) = \sum_{v \in S} b_v$.

**Theorem.** Let $D = (V, A)$ be a finite directed graph with real bounds $d \le c$ on the arcs. With prescribed net inflows $b_v$, $\sum_v b_v = 0$, a flow with $d \le f \le c$ and $f(\delta^{\mathrm{in}}(v)) - f(\delta^{\mathrm{out}}(v)) = b_v$ exists if and only if $b(S) \le c(\delta^{\mathrm{in}}(S)) - d(\delta^{\mathrm{out}}(S))$ for every $S \subseteq V$.

This follows by adding one vertex $r$ and, for each $v$, an arc from $v$ to $r$ with both bounds $b_v$ when $b_v \ge 0$ and an arc from $r$ to $v$ with both bounds $-b_v$ when $b_v < 0$. (With net outflows, replace $b$ by $-b$.)

## Sources

- A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI and University of Amsterdam, 2017, <https://homepages.cwi.nl/~lex/files/dict.pdf>, §4.5
