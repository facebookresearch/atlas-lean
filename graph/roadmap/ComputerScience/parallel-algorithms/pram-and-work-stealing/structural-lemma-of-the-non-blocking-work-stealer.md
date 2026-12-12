# Structural lemma of the non-blocking work stealer

Consider a [linearized execution of the non-blocking work stealer](linearized-execution-of-the-non-blocking-work-stealer.md) of Arora, Blumofe and Plaxton on a computation dag, with its enabling tree, in which each enabled node is joined to its designated parent, the node whose execution enabled it. At any state of the execution, let a process's deque contain nodes $v_1, \dots, v_k$ from bottom to top, let $v_0$ be its assigned node if it has one, and suppose none of these is the root, so each $v_i$ has a designated parent $u_i$. Then for each $i \ge 1$ for which $u_{i-1}$ is defined ($i \ge 1$ if there is an assigned node, $i \ge 2$ otherwise), $u_i$ is an ancestor of $u_{i-1}$ in the enabling tree, properly for $i \ge 2$, while $u_1 = u_0$ is allowed; equivalently the defined designated parents $u_k, \dots, u_1(, u_0)$ lie in this order on a root-to-leaf path.

## Depends on

- [Linearized execution of the non-blocking work stealer](linearized-execution-of-the-non-blocking-work-stealer.md)

## Sources

- N. S. Arora, R. D. Blumofe and C. G. Plaxton, "Thread scheduling for multiprogrammed multiprocessors", *Theory of Computing Systems* 34(2):115–144, 2001; author's version <https://www.cs.utexas.edu/~plaxton/pubs/2001/tocs.ps>: §3.4, Lemma 3 (Structural Lemma), its proof and Figures 6–9 (pp. 12–14).
- R. D. Blumofe and C. E. Leiserson, "Scheduling multithreaded computations by work stealing", *Journal of the ACM* 46(5):720–748, 1999
