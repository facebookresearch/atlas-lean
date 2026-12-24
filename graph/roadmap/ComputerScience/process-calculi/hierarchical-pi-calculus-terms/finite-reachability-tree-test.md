# A finite reachability tree test for infinite runs

Consider a finitely branching well-structured transition system $(S,\to,\preceq)$ with strong compatibility: whenever $s\preceq t$ and $s\to u$, some $v$ satisfies $t\to v$ and $u\preceq v$. Here $\preceq$ is a well-quasi-order on the states. Assume that the finite set of successors of a state can be computed and that $\preceq$ can be decided, using the same effective representation of states.

For $s_0\in S$, start a tree with an unmarked root labelled $s_0$. Each unmarked node labelled $s$ has one child for each $t$ with $s\to t$, labelled $t$. Mark that child if some strict ancestor of the child has a label $u$ with $u\preceq t$. Marked nodes have no children.

The tree is finite. There is an infinite run $s_0\to s_1\to\cdots$ if and only if the tree contains a marked node, and the presence of such a node is decidable from the code of $s_0$.

## Depends on

- [WSTS](../../concurrent-systems-and-protocols/well-structured-transition-systems/wsts.md)
- [Strongly Compatible](../../concurrent-systems-and-protocols/well-structured-transition-systems/strongly-compatible.md)
- [Finitely Branching](../../concurrent-systems-and-protocols/well-structured-transition-systems/finitely-branching.md)

## Proof depends on

- [König's lemma for finitely branching graphs](../../concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md)

## Sources

- Roland Meyer, [On Boundedness in Depth in the π-Calculus](https://opendl.ifip-tc6.org/db/conf/ifipTCS/ifipTCS2008/Meyer08.pdf), IFIP TCS 2008, §4, p. 485 (finite branching and one-step simulation), and §4.3, p. 487 (effectivity assumptions, tree construction and Proposition 3).
- Emanuele D'Osualdo and C.-H. Luke Ong, [On Hierarchical Communication Topologies in the π-calculus](https://doi.org/10.1007/978-3-662-49498-1_7), ESOP 2016, LNCS 9632, Springer, pp. 149–175; read as [arXiv:1601.01725v2](https://arxiv.org/abs/1601.01725v2), in the numbering and pagination of that version: §3, proof of Lemma 1, p. 13 (the finite-branching tree principle only).
