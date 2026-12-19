# The freeze-tag problem

Let $R = \{v_0, v_1, \dots, v_{n-1}\}$ be $n$ robots at points of a metric space with distance $d$, several robots possibly at one point. The robot at $v_0$, the *source*, is initially awake; all other robots are initially asleep. An awake robot moves at unit speed, so travelling from $u$ to $v$ takes time $d(u, v)$, and it awakens a sleeping robot by reaching that robot's position; from then on the awakened robot can awaken others too.

A strategy is described by a *wake-up tree*: a directed binary tree rooted at $v_0$ that spans $R$, in which, if robot $r$ is awakened by robot $r'$, the two children of $r$ are the robots awakened next by $r$ and by $r'$. The *makespan* of a wake-up tree is its depth, the greatest length, measured by $d$, of a directed path from $v_0$ to a leaf; it is the time at which the last robot is awakened. The **freeze-tag problem** asks for a wake-up tree of least makespan. Equivalently, in the complete graph on $R$ weighted by $d$, it asks for a spanning binary tree rooted at $v_0$ of least depth.

## Depends on

- [Metric cost function](../../../approximation-algorithms/double-tree-approximation-for-metric-tsp/is-metric-cost.md)

## Sources

- E. M. Arkin, M. A. Bender, S. P. Fekete, J. S. B. Mitchell and M. Skutella, "The freeze-tag problem: how to wake up a swarm of robots", *Algorithmica* 46 (2006), 193–221, doi:[10.1007/s00453-006-1206-1](https://doi.org/10.1007/s00453-006-1206-1); author copy arXiv:cs/0402045v2, Section 1.2: "Let R = {v0, v1, . . . , vn−1} ⊂ D be a set of n robots in a domain D. We assume that the robot at v0 is the source robot, which is initially awake; all other robots are initially asleep."; "A solution to the FTP can be described by a wake-up tree T which is a directed binary tree, rooted at v0, spanning all robots R. … If a robot r is awakened by robot r′, then the two children of robot r in this tree are the robots awakened next by r and r′, respectively. Our objective is to determine an optimal wake-up tree, T∗, that minimizes the depth"; "We also refer to the depth as the makespan of a wake-up tree."; and "In a complete weighted graph G (the vertices correspond to robots and edge weights represent distances between robots), find a binary spanning tree of minimum depth that is rooted at a given vertex v0".
- [The Open Problems Project, problem 35](https://topp.openproblem.net/p35), source file `Problems/P.000035` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement (one awake robot; "One robot can only awaken another when they are in the same location."; "The n robots are initially at n points of a metric space.").
