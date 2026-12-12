# Linearized execution of the non-blocking work stealer

Let $G$ be a finite [computation dag](../work-span-model-and-brent-s-theorem/dag.md) whose nodes are the instructions of a multithreaded computation. Assume that $G$ has exactly one *root* node of in-degree $0$ and that every node has out-degree at most $2$. A node not yet executed is *ready* when all of its in-neighbors have been executed. Fix $P \ge 1$ processes. A *state* consists of:

- the set of executed nodes;
- for each process $q$, an *assigned node* $a_q$, which is a node of $G$ or nothing;
- for each process $q$, a *deque* $D_q$, a finite sequence of nodes listed from bottom to top.

Initially no node is executed, one process has the root as its assigned node, the others have none, and every deque is empty. A *linearized execution of the non-blocking work stealer* of Arora, Blumofe and Plaxton is a finite or infinite sequence of states, each obtained from the previous one by one of the following atomic steps.

- *Assigned-node execution* by a process $q$ whose assigned node $v$ is a node. The node $v$ becomes executed. The out-neighbors of $v$ that this makes ready are the nodes *enabled* by $v$; there are $0$, $1$ or $2$ of them.
    - With $0$ enabled nodes, $q$ removes the bottom node of $D_q$ and makes it its assigned node, or has no assigned node if $D_q$ is empty.
    - With $1$ enabled node, that node becomes the assigned node of $q$.
    - With $2$ enabled nodes, $q$ adds one of them at the bottom of $D_q$ and the other becomes its assigned node; either choice is allowed.
- *Successful steal* by a process $q$ with no assigned node from a process $q'$ whose deque is nonempty: the top node of $D_{q'}$ is removed from it and becomes the assigned node of $q$.

Steal attempts that fail and calls to yield leave the state unchanged, so they are not steps. If the execution of $u$ enables $v$, then $(u, v)$ is an *enabling edge* and $u$ is the *designated parent* of $v$. Every enabled node has exactly one designated parent, so the enabling edges form a tree rooted at the root, the *enabling tree* of the execution; different executions may have different enabling trees.

## Depends on

- [Computation DAG](../work-span-model-and-brent-s-theorem/dag.md)

## Sources

- N. S. Arora, R. D. Blumofe and C. G. Plaxton, "Thread scheduling for multiprogrammed multiprocessors", *Theory of Computing Systems* 34(2):115–144, 2001; author's version <https://www.cs.utexas.edu/~plaxton/pubs/2001/tocs.ps>: §2, the computation dag with out-degree at most $2$ and one root (p. 3); §3.1, the scheduling loop of Figure 3 and its description, executing the assigned node and enabling $0$, $1$ or $2$ children, popBottom, pushBottom and steals by popTop (pp. 7–9); §3.2–3.3, the relaxed deque semantics, under which owner invocations and thief invocations that do not return NIL are linearizable and a thief invocation returning NIL does not change the deque (pp. 9–12); §3.4, the linearization of assigned-node executions, enabling edges, designated parents and the enabling tree (p. 12).
