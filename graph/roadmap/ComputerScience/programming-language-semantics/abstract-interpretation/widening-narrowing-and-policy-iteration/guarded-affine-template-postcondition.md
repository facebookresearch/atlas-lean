# Template postcondition of a guarded affine assignment

Let $n,m,k$ be nonnegative integers. Consider a transition between two program locations with template matrices $T\in\mathbb R^{m\times n}$ at the source and $U\in\mathbb R^{k\times n}$ at the target. The guard is an H-polyhedron $G=\{x\in\mathbb R^n : Bx\le g\}$ with $B\in\mathbb R^{s\times n}$, $g\in\mathbb R^s$ and $s\ge 0$ an integer. From a state $x\in G$ the transition assigns $x'=Mx+d$, where $M\in\mathbb R^{n\times n}$ and $d\in\mathbb R^n$.

Let $a\in\Sigma_T$ be the canonical representative of the input bounds. Put $P=\gamma_T(a)\cap G$, where $\gamma_T$ is concretization. When $a\ne\bot_T$, $P$ is described by the inequalities $T_jx\le a_j$ for the $j$ with $a_j\in\mathbb R$ together with $Bx\le g$. When $a=\bot_T$, $P$ is empty. The *abstract postcondition* in $\Sigma_U$ is defined as follows:

- For $P=\varnothing$ it is $\bot_U$.
- For $P\ne\varnothing$ and $k=0$ it is $\top_U$.
- Otherwise use the template abstraction $q=\alpha_{UM}(P)$. For each row $U_i$ of $U$, the output bound is $q_i+U_i d$ if $q_i$ is finite and $+\infty$ if $q_i=+\infty$.

## Depends on

- [Template polyhedra and their concretization](template-polyhedra.md)
- [Template abstraction by nonnegative multipliers](template-abstraction.md)
- [H-polyhedron](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/h-polyhedron.md)

## Sources

- S. Sankaranarayanan, H. B. Sipma, and Z. Manna, [*Scalable Analysis of Linear Systems using Mathematical Programming*](https://theory.stanford.edu/~srirams/papers/vmcai05.pdf), VMCAI 2005, §2.2 after Definition 3, §3.1, Definitions 5, 7 and 8, and §3.2, Definition 11 and the computation before Example 8 (authors' PDF, pp. 4, 6, 8–9 and 11–12).
