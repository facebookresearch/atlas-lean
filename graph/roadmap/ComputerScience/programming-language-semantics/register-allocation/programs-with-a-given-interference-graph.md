# Programs with a given interference graph

For every finite undirected graph $G$ in which every vertex lies on an edge, there is a program whose interference graph is $G$ together with one more vertex joined to every vertex of $G$. This is the construction of Chaitin et al., in the form given by Bouchez, Darte, Guillon and Rastello.

Two variables *interfere* when they are live at a common program point ([live-variables analysis](../static-analysis/live-variables-analysis.md)), and the interference graph has the variables as vertices and an edge between every two interfering variables. On $P_G$ below this coincides with the interference of [Interference graphs](interference-graphs.md), where two variables interfere when they belong to a common live-out set or one is defined by an instruction at whose exit the other is live: in $P_G$ two variables are live together only at the exits of the definitions of $v$ and of $x$ in a block $B_{u,v}$ and at the entry of a block $B_u$, which follows the exit of a definition of $x$, while at the exit of the definition of $u$ only $u$ is live. In general the two notions differ: the variable of an isolated vertex of $G$ would only be read, in a block with no predecessor, and would interfere with $x$ in the first sense but with no variable in the second.

**Construction.** Let $G=(V,E)$ be a finite undirected graph in which every vertex is an endpoint of at least one edge. The program $P_G$ has one variable for each vertex $u\in V$ and one further variable $x$, and the following control-flow graph:

- for each edge $\{u,v\}\in E$, a block $B_{u,v}$ that defines $u$ and $v$ and then $x$ from them (for instance $u=1$, $v=2$, $x=u+v$);
- for each vertex $u\in V$, a block $B_u$ that reads $u$ and $x$ and returns a new value (for instance $\mathtt{return}\ u+x$);
- each block $B_{u,v}$ is a direct predecessor of the blocks $B_u$ and $B_v$;
- an entry block that branches to every block $B_{u,v}$.

$P_G$ has $|V|+|E|+1$ blocks.

**Lemma.** The interference graph of $P_G$ is $G$ together with the vertex $x$ and an edge $\{u,x\}$ for every $u\in V$.

Chaitin et al. let two variables interfere when one of them is live at a definition of the other. Bouchez, Darte, Guillon and Rastello note that this coincides with interference by a common live point for *strict* programs, those in which every control-flow path from the entry to a use of a variable passes through a definition of it, and that the programs of their constructions are strict; in $P_G$ every block $B_u$ is entered only from blocks $B_{u,v}$, which define $u$ and $x$. Bouchez et al. state the construction for an arbitrary graph; this page assumes that every vertex lies on an edge, so that every block $B_u$ has a predecessor.

The original program of Chaitin et al. is written in PL/I: a procedure with one static variable $\mathrm{NODE}_i$ per vertex, which jumps to a code fragment for a given edge; the fragment for an edge $(\mathrm{NODE}_i,\mathrm{NODE}_j)$ sums the two variables into a variable $X$ "in order to make them interfere" and then jumps to a fragment that uses $X$ and $\mathrm{NODE}_i$, or one that uses $X$ and $\mathrm{NODE}_j$. Pereira and Palsberg draw this program and its interference graph for the cycle of length four.

## Proof sketch

In $B_{u,v}$ the variables $u$, $v$ and $x$ are all live after the definition of $x$, since $u$ and $x$ are read in $B_u$ and $v$ and $x$ in $B_v$; so $u$, $v$ and $x$ pairwise interfere. A variable $u\in V$ is live only in the blocks $B_{u,v}$ after its definition and in $B_u$ before its use, so two vertex variables are live at a common point only inside a block $B_{u,v}$, that is, only when $\{u,v\}\in E$.

## Depends on

- [Interference graphs](interference-graphs.md)
- [Live-variables analysis](../static-analysis/live-variables-analysis.md)

## Proof depends on

None.

## Sources

- F. Bouchez, A. Darte, C. Guillon and F. Rastello, "Register allocation: what does the NP-completeness proof of Chaitin et al. really prove?", Annual Workshop on Duplicating, Deconstructing, and Debunking (WDDD 2006), held with ISCA 2006, Boston (refereed workshop proceedings), <https://pharm.ece.wisc.edu/wddd/2006/papers/wddd_05.pdf>: Section 2 with footnote 2 (strict programs and Chaitin et al.'s notion of interference), and Figures 1 and 2 (PDF pp. 3–4).
- G. J. Chaitin, M. A. Auslander, A. K. Chandra, J. Cocke, M. E. Hopkins and P. W. Markstein, "Register allocation via coloring", *Computer Languages* 6 (1981) 47–57: Section 3 (interference of names, pp. 48–49) and Appendix 2, "Proof that all graphs can arise in register allocation" (p. 56).
- F. M. Q. Pereira and J. Palsberg, "Register allocation after classical SSA elimination is NP-complete", *Foundations of Software Science and Computation Structures (FoSSaCS 2006)*, <https://web.cs.ucla.edu/~palsberg/paper/fossacs06.pdf>: Section 1.3 and Fig. 4 (a) and (b), top.
