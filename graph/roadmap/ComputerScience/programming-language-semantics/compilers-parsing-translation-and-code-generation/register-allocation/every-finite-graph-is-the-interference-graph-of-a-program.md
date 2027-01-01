# Every finite graph is the interference graph of a program

Let $G$ be a finite simple graph with vertex set $V$ and edge set $E$. Take one temporary $t_v$ for each $v \in V$, and let $P_G$ be the program whose control-flow graph consists of the following parts.

- One block for each vertex $v$: the assignment $t_v = 0$, followed by $\mathtt{output}\ t_v$.
- One block for each edge $\{u, v\}$, in a fixed order of $u$ and $v$: the assignments $t_u = 0$ and $t_v = 0$, followed by $\mathtt{output}\ t_u + t_v$.
- A tree of branch instructions, whose conditions contain no temporary (for instance tests of input values), that leads from the entry to the first instruction of each block. The last instruction of each block leads to the exit. If $V$ is empty, the program consists of the entry and the exit.

Then the [interference graph](interference-graphs.md) of $P_G$, computed from the result of [live-variables analysis](../../static-analysis/live-variables-analysis.md), is $G$, with $t_v$ in place of $v$. The program $P_G$ has $O(|V| + |E|)$ instructions and is computed from $G$ in time polynomial in $|V| + |E|$. So for every natural number $k$, $P_G$ can be allocated to $k$ registers if and only if $G$ is $k$-colorable.

## Depends on

- [Interference graphs](interference-graphs.md)
- [Live-variables analysis](../../static-analysis/live-variables-analysis.md)

## Proof depends on

- [Live variables in blocks that define before use](../../static-analysis/live-variables-in-blocks-that-define-before-use.md), for the live sets of $P_G$, block by block, with the temporaries $t_v$ as the tracked variables

## Expansion

First compare the construction with the reduction of Chaitin et al. from graph coloring, which F. M. Q. Pereira and J. Palsberg, *Register allocation after classical SSA elimination is NP-complete*, Foundations of Software Science and Computation Structures (FoSSaCS 2006), Section 1.1 (not read; unverified), describe as showing that every graph is the interference graph of some program. The live sets of the program are computed block by block by the page on [blocks that define before use](../../static-analysis/live-variables-in-blocks-that-define-before-use.md), which also gives the interference graph as the union over the blocks.

## Related topics

- [Register allocation is NP-complete](register-allocation-is-np-complete.md)

## Sources

- Results of this kind are known, see the Expansion. The construction given here and its proof are derived here.
