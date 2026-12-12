# Generalized arc consistency of the global cardinality constraint by flows

A global cardinality constraint with fixed quota intervals has a solution iff its value network has a feasible flow; given one integral feasible flow, a value is unsupported exactly when its arc carries no flow and its endpoints lie in different strongly connected components of the residual graph (Régin, 1996, in the fixed-demand form of van Hoeve and Katriel).

Let $C=\mathrm{GCC}(X,(l_i),(u_i))$ be a [global cardinality constraint](global-cardinality-constraint.md) on $k\ge1$ variables over the fixed value set $V$ of size $d\ge1$, with fixed integer quotas, and let $G(C)$ be its value network (arcs $s\to x_j$ with bounds $[1,1]$, $x_j\to a$ with bounds $[0,1]$ for $a\in D_j$, $a_i\to t$ with bounds $[l_i,u_i]$). Let $m=\sum_j|D_j|$. Every feasible flow of $G(C)$ is an $s$–$t$ flow of value $k$.

**Theorem.**

1. $C$ has an allowed tuple iff $G(C)$ has a feasible flow, and then it has an integral one.
2. Let $f$ be an integral feasible flow of $G(C)$ and $G(C)_f$ its residual graph (an arc $(u,v)$ where $f$ is below the upper bound, a reverse arc $(v,u)$ where $f$ is above the lower bound). A value $a\in D_j$ has a support on $C$ iff $f(x_j,a)=1$ or $x_j$ and $a$ are strongly connected in $G(C)_f$.
3. Hence, given $f$, [generalized arc consistency](../generalized-arc-consistency.md) is enforced by one strongly connected components computation, in time linear in the size of $G(C)$, that is $O(m+k+d)$.

Régin computes the initial flow by augmenting paths and states the cost of GAC on one constraint as $O(k^2d)$, for an input in which domains are listed explicitly and quotas are integers that may be replaced by $\min(u_i,k)$ without changing the constraint. Quimper, López-Ortiz, van Beek and Golynski lowered the cost of GAC to $O(k^{1.5}d)$.

## Proof sketch

*Item 1.* By the tuple–flow bijection, solutions correspond to integral feasible flows; integral bounds give an integral feasible flow whenever a feasible one exists.

*Item 2* is van Hoeve and Katriel's Corollary 8 (GAC iff every variable–value arc belongs to some integral feasible flow) with their Theorem 9. For an arc $(x_j,a)$ with $f(x_j,a)=0$, which has bounds $[0,1]$, the unit-arc theorem (item 1) says that some integral flow of value $k$ uses it iff $x_j$ and $a$ are strongly connected in $G(C)_f$; if $f(x_j,a)=1$ the value is supported by $f$ itself.

Régin's 1996 paper states the corresponding Corollary 2 in his own network, which orients the arcs from $s$ through values to variables and to $t$, and carries a return arc $(t,s)$ with bounds $[0,\infty)$. With that unfixed return arc in the residual graph, a cycle through its reverse can wrongly certify a support: for $x_1\in\{a,b\}$, $x_2\in\{a\}$ and quotas $[0,1]$ the only solution is $(b,a)$, yet $a\to x_1\to b\to s\to t\to x_2\to a$ is a residual cycle there. In the fixed-demand network above, $x_1$ and $a$ are not strongly connected.

*Item 3.* The network has $k+d+2$ vertices and $m+k+d$ arcs, so its residual graph has $k+d+2$ vertices and at most $2(m+k+d)$ arcs (parallel arcs allowed). Built in compressed sparse row form in $O(m+k+d)$ instructions, its strongly connected components are computed in $O(m+k+d)$ word-RAM instructions by the linked linear-time algorithm (Régin uses Tarjan's; any linear-time algorithm serves), and comparing the component indices of the two endpoints of each variable–value arc takes $O(m)$ more. With $k\ge1$ and $d\ge1$ the size is positive.

## Depends on

- [Global cardinality constraint and its value network](global-cardinality-constraint.md): the constraint, the network and the tuple–flow bijection.
- [Generalized arc consistency](../generalized-arc-consistency.md): supports and GAC.
- [Strongly connected vertices](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/strongly-connected-components/strongly-connected.md): the relation used in item 2.

## Proof depends on

- [Flows with bounds and supplies by maximum flow](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/circulations-with-bounds-by-maximum-flow.md): a network with bounds has a feasible flow iff an auxiliary maximum flow saturates its source arcs, and then an integral one; used for item 1.
- [Changing the flow on a unit arc of a fixed-value flow](../../../graph-algorithms/spanning-trees-flows-matchings/fixed-value-flow-rerouting/rerouting-a-fixed-value-flow.md): for an unused variable–value arc (bounds $[0,1]$, flow 0), some flow of the same value $k$ uses it iff its endpoints are strongly connected in the residual graph.
- [Topological sort and Kosaraju SCC in O(n + m) word-RAM time](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/depth-first-search-applications-on-the-word-ram/linear-time-dfs-word-ram.md): its item (iv) computes the strongly connected components of the residual graph in item 3.

## Sources

- W.-J. van Hoeve and I. Katriel, "Global constraints", in F. Rossi, P. van Beek and T. Walsh (eds.), *Handbook of Constraint Programming*, Elsevier (2006), chapter 6, 169–208, doi:10.1016/S1574-6526(06)80010-6; author copy [https://www.andrew.cmu.edu/user/vanhoeve/papers/chapter.pdf](https://www.andrew.cmu.edu/user/vanhoeve/papers/chapter.pdf). The fixed-demand network, Theorem 7, Corollary 8, Theorem 9, Fig. 7.4 and the complexity remarks of §7.3.2 (section and theorem numbers of the author copy).
- J.-C. Régin, "Generalized arc consistency for global cardinality constraint", *Proceedings of the Thirteenth National Conference on Artificial Intelligence (AAAI-96)*, AAAI Press (1996), 209–215, [https://aaai.org/papers/031-AAAI96-031-generalized-arc-consistency-for-global-cardinality-constraint/](https://aaai.org/papers/031-AAAI96-031-generalized-arc-consistency-for-global-cardinality-constraint/). Theorem 1 (flow integrality), Proposition 2, Theorems 2–4 and Corollaries 1–4 with proofs, and the conclusion's $O(|X(C)|^2|D(C)|)$ bound, pp. 211–214.
- C.-G. Quimper, A. López-Ortiz, P. van Beek and A. Golynski, "Improved algorithms for the global cardinality constraint", *Principles and Practice of Constraint Programming – CP 2004*, Lecture Notes in Computer Science 3258 (2004), 542–556, doi:10.1007/978-3-540-30201-8_40. The $O(|X|^{1.5}|D|)$ domain consistency algorithm, abstract and §3.
- R. Tarjan, "Depth-first search and linear graph algorithms", *SIAM Journal on Computing* 1(2) (1972), 146–160, doi:10.1137/0201010. Linear-time strongly connected components.
