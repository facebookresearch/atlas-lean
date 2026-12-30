# Deduction trees for binary branching VASS

Write $\mathbb N=\{0,1,2,\ldots\}$. A binary branching VASS of dimension $d\in\mathbb N$ is a tuple $(Q,U,T)$, where $Q$ is a finite set of states, $U\subseteq Q\times\mathbb Z^d\times Q$ is a finite set of unary rules, and $T\subseteq Q^3$ is a finite set of split rules. A deduction tree of $(Q,U,T)$ is a finite rooted tree with labels in $Q\times\mathbb N^d$. No node has more than two children. A node labeled $(q,v)$ with one child must have child label $(p,v+u)$ for some $(q,u,p)\in U$, with componentwise addition and $v+u\in\mathbb N^d$. A node labeled $(q,v)$ with two children must admit an indexing of the children with labels $(p_1,v_1)$ and $(p_2,v_2)$ such that $(q,p_1,p_2)\in T$ and $v_1+v_2=v$. The two child states need not be distinct. The rules impose no condition on leaves. For a separately chosen subset $L\subseteq Q$, a deduction tree is $L$-leaf-covering if every leaf has its state in $L$. It has zero-vector leaves in $L$ if every leaf is labeled $(\ell,\mathbf 0)$ for some $\ell\in L$, where $\mathbf 0$ is the zero vector of dimension $d$.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Lazić and S. Schmitz, "Non-Elementary Complexities for Branching VASS, MELL, and Extensions", ACM Transactions on Computational Logic 16(3), article 20 (2015), arXiv:1401.6785v3, Sections 3.1.1–3.1.2, 3.2.1–3.2.2, and 3.3.2.
