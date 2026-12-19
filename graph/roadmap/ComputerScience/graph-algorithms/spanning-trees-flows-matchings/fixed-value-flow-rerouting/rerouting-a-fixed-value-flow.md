# Changing the flow on a unit arc of a fixed-value flow

Let $G=(V,A)$ be a finite directed multigraph with distinct vertices $s,t$; arcs are labels, so parallel arcs, antiparallel arcs and loops are allowed. Each arc $a$ has integers $d(a)\ge 0$ and $c(a)$ (demand and capacity). A [feasible $s$–$t$ flow](feasible.md) is a function $f:A\to\mathbb Z$ with $d(a)\le f(a)\le c(a)$ for all $a$ and [net inflow](net-in.md) zero at every vertex other than $s$ and $t$; its [value](flow-value.md) is the net outflow of $s$. The [residual graph](residual-graph.md) $G_f$ has, for each arc $a$ from $u$ to $v$, an arc from $u$ to $v$ if $f(a)<c(a)$ and an arc from $v$ to $u$ if $f(a)>d(a)$. Every vertex is reachable from itself.

**Theorem.** Let $f$ be a feasible $s$–$t$ flow of value $\varphi$ and $a$ an arc from $u$ to $v$ with $d(a)=0$ and $c(a)=1$. Then $f(a)\in\{0,1\}$, and:

1. If $f(a)=0$, there is a feasible $s$–$t$ flow $g$ of value $\varphi$ with $g(a)=1$ iff $u$ is reachable from $v$ in $G_f$, equivalently iff $u$ and $v$ are [strongly connected](../../traversal-and-connectivity/strongly-connected-components/strongly-connected.md) in $G_f$.
2. If $f(a)=1$, there is a feasible $s$–$t$ flow $g$ of value $\varphi$ with $g(a)=0$ iff $v$ is reachable from $u$ in $G_f$, equivalently iff $u$ and $v$ are strongly connected in $G_f$.

## Sources

- W.-J. van Hoeve and I. Katriel, "Global constraints", in F. Rossi, P. van Beek and T. Walsh (eds.), *Handbook of Constraint Programming*, Elsevier (2006), chapter 6, 169–208, doi:10.1016/S1574-6526(06)80010-6; author copy [https://www.andrew.cmu.edu/user/vanhoeve/papers/chapter.pdf](https://www.andrew.cmu.edu/user/vanhoeve/papers/chapter.pdf). Flows with demands, the residual graph and Theorem 2 (an arc $a$ with $f(a)=0$) in §7.1.2; Theorem 9 and its use in §7.3.2 (section and theorem numbers of the author copy).
- M. J. Maher, N. Narodytska, C.-G. Quimper and T. Walsh, "Flow-based propagators for the SEQUENCE and related global constraints", *Principles and Practice of Constraint Programming – CP 2008*, Lecture Notes in Computer Science 5202 (2008), 159–174, doi:10.1007/978-3-540-85958-1_11. The residual graph and the strongly-connected-components test for pushing an extra unit of flow through an edge, and the remark that removing a unit is checked similarly, §2 of arXiv:0909.4452v1, [https://arxiv.org/abs/0909.4452v1](https://arxiv.org/abs/0909.4452v1).
