# Shortest-path distance in a directed graph with edge costs

Let $G = (V, E)$ be a directed graph with a finite set $V$ of nodes and a set $E \subseteq V \times V$ of edges, none of which is a self-loop $(v, v)$, and let $c : E \to \mathbb{R}$ assign a cost $c(e)$ to each edge $e$. Write $n = |V|$ and $m = |E|$. A *path* from $u$ to $v$ is a sequence $p = \langle v_0, v_1, \dots, v_k \rangle$ of nodes with $k \ge 0$, $v_0 = u$, $v_k = v$ and $(v_{i-1}, v_i) \in E$ for $1 \le i \le k$; its nodes need not be distinct. Its *cost* is $c(p) = \sum_{i=1}^{k} c(v_{i-1}, v_i)$, so the path $\langle u \rangle$, which has no edge, costs $0$. The node $v$ is *reachable* from $u$ if there is a path from $u$ to $v$. A *shortest path* from $u$ to $v$ is a path $p$ from $u$ to $v$ with $c(p) \le c(q)$ for every path $q$ from $u$ to $v$. The *shortest-path distance* from $u$ to $v$ is

$$
\mu(u, v) = \begin{cases} +\infty & \text{if there is no path from } u \text{ to } v, \\ -\infty & \text{if there is a path but no shortest path from } u \text{ to } v, \\ c(p) & \text{otherwise, where } p \text{ is a shortest path from } u \text{ to } v. \end{cases}
$$

## Sources

- K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*, Springer, 2008: Sect. 2.9, pp. 49–50 (directed graphs, edge costs, paths, the convention $n = |V|$ and $m = |E|$, no self-loops unless mentioned), and Sect. 10.1, pp. 192–193 (the cost of a path, shortest paths and the shortest-path distance $\mu(s, v)$).
