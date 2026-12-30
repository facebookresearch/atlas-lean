# Live variables in blocks that define before use

Let a control-flow graph be given with the set $\mathrm{Vars}$ of the variables tracked by [live-variables analysis](live-variables-analysis.md). *Variable* always means an element of $\mathrm{Vars}$, and that a variable occurs in an expression or is assigned refers to these only. An input value that is tested but not tracked is not a variable in this sense.

Call a sequence $v_1,\dots,v_r$ of pairwise distinct nodes, $r\ge1$, a *block* if each $v_i$ is an assignment $X_i=E_i$ or an instruction `output` $E_i$, and $v_{i+1}$ is the only successor of $v_i$ for $i<r$. The block *defines before use* if every variable that occurs in $E_i$ is assigned by some $v_j$ with $j<i$.

Suppose that pairwise disjoint blocks are given, each of which defines before use, with the following two properties. Every node that lies in no block, such as the entry, the exit or a branch, assigns no variable, and no variable occurs in its expression, if it has one. Every successor of the last node of a block, and every successor of a node that lies in no block, is the first node of a block or lies in no block.

Then the result of [live-variables analysis](live-variables-analysis.md) is computed block by block:

1. No variable is live before a node that lies in no block, before the first node of a block, or on leaving the last node of a block.
2. In a block $v_1,\dots,v_r$, a variable $X$ is live before $v_i$ if and only if there is $j$ with $i\le j\le r$ such that $X$ occurs in $E_j$ and none of $v_i,\dots,v_{j-1}$ assigns $X$. For $i<r$, the variables live on leaving $v_i$ are those live before $v_{i+1}$.

In particular, two variables interfere in the sense of [interference graphs](../compilers-parsing-translation-and-code-generation/register-allocation/interference-graphs.md) if and only if, in one of the blocks, both are live on leaving some node, or one is assigned by a node on leaving which the other is live.

## Depends on

- [Live-variables analysis](live-variables-analysis.md)
- [Interference graphs](../compilers-parsing-translation-and-code-generation/register-allocation/interference-graphs.md)

## Proof depends on

None.

## Expansion

Compare the statement with the published account of live-variable analysis by basic blocks cited below, where a block is summarized by the variables it uses before defining them and the variables it defines before using them.

## Sources

- A. V. Aho, M. S. Lam, R. Sethi and J. D. Ullman, *Compilers: Principles, Techniques, and Tools*, 2nd ed., Addison-Wesley, 2006, Section 9.2.5, pp. 608–610 (not read; unverified): background, for live-variable analysis on basic blocks.
- The statement in this form and its proof are derived here.
