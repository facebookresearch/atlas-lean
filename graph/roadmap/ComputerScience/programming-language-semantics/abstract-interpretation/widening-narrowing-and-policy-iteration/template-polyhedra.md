# Template polyhedra and their concretization

Fix a real $m \times n$ matrix $T$, with $m,n \ge 0$ integers. Its rows $T_i$ specify which linear forms of a state $x \in \mathbb R^n$ to bound. In the sources' notation $Sx+c\ge 0$, the matrix is $S=-T$ and $c$ is the vector of bounds.

For $m>0$ the abstract domain $\Sigma_T$ consists of vectors $c$ of length $m$ over the extended reals $\mathbb R \cup \{-\infty,+\infty\}$, ordered coordinatewise for vector comparisons. The *concretization* of $c$ is the template polyhedron

$$
\gamma_T(c)=\{x\in\mathbb R^n : T_i x \le c_i \text{ for every } 1\le i\le m\}.
$$

A bound $+\infty$ imposes no restriction. A bound $-\infty$ makes the set empty. For finite bounds the inequalities are those of an H-polyhedron. Write $\bot_T$ and $\top_T$ for the constant vectors with entries $-\infty$ and $+\infty$, respectively.

For $m=0$ use two distinct elements $\bot_T$ and $\top_T$, with concretizations $\varnothing$ and $\mathbb R^n$, respectively.

For $a,b\in\Sigma_T$, write $a\preceq_T b$ if and only if $\gamma_T(a)\subseteq\gamma_T(b)$. This is the *semantic preorder*. Two elements are equivalent when they have the same concretization.

## Depends on

- [H-polyhedron](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/h-polyhedron.md)

## Sources

- S. Sankaranarayanan, H. B. Sipma, and Z. Manna, [*Scalable Analysis of Linear Systems using Mathematical Programming*](https://theory.stanford.edu/~srirams/papers/vmcai05.pdf), VMCAI 2005, §2.1, Definition 1, and §3.1, Definitions 5 and 6 (authors' PDF, pp. 2–3 and 6–7).
- S. Gaubert, E. Goubault, A. Taly, and S. Zennou, [*Static Analysis by Policy Iteration on Relational Domains*](https://www.lix.polytechnique.fr/Labo/Sarah.Zennou/Papers/Esop07.pdf), ESOP 2007, §2.2 (authors' PDF, pp. 5–6, template constraint matrices and vector order).
