# Top-down CYK marking identifies exactly the supported values

Let $G$ be a context-free grammar in Chomsky normal form without empty productions, with start symbol $S$. Let $V[i,j]$ be the bottom-up CYK table for $j$ consecutive positions starting at $i$ in a sequence of $n\ge 1$ distinct variables with finite terminal domains $D_1,\ldots,D_n$.

If $S\notin V[1,n]$, no word permitted by the domains belongs to $L(G)$, the language of $G$. Otherwise mark $(1,n,S)$. In decreasing order of length $j>1$, for each marked $(i,j,A)$, rule $A\to BC$, and split $1\le k<j$ with $B\in V[i,k]$ and $C\in V[i+k,j-k]$, mark both $(i,k,B)$ and $(i+k,j-k,C)$.

For each $1\le i\le n$ and each $a\in D_i$, there is a marked $(i,1,A)$ with a rule $A\to a$ **if and only if** there is a word $w=w_1\cdots w_n\in L(G)$ of length $n$ with $w_i=a$ and $w_h\in D_h$ for every $1\le h\le n$. Keeping exactly these values enforces generalized arc consistency on GRAMMAR.

## Depends on

- [The CYK table over variable domains](domain-cyk-table.md): the two child cells of a split.
- [GRAMMAR and REGULAR constraints](grammar-constraint.md): the accepted assignments.
- [Generalized arc consistency](../generalized-arc-consistency.md): support of a domain value.

## Proof depends on

- [Which nonterminals occur in a domain CYK cell?](domain-cyk-cell-correctness.md): both children of a marked split must derive words compatible with their own intervals.

## Sources

- C.-G. Quimper and T. Walsh, [“Global grammar constraints”](https://cquimper.github.io/publications/grammars.pdf), CP 2006, §3, Theorem 1 and Algorithm 1, pp. 752–753.
- C.-G. Quimper and T. Walsh, [“Decomposing global grammar constraints”](https://cquimper.github.io/publications/decgrammars.pdf), CP 2007, Algorithm 1, lines 16–19, p. 593: the right child starts at $i+k$, and both children are retained.
- G. Katsirelos, S. Maneth, N. Narodytska and T. Walsh, [“Restricted global grammar constraints”](https://doi.org/10.1007/978-3-642-04244-7_40), CP 2009, §4, proof of Theorem 3 ([arXiv version](https://arxiv.org/abs/0906.5233v1)). The authors also credit M. Sellmann, [“The theory of grammar constraints”](https://doi.org/10.1007/11889205_38), CP 2006, pp. 530–544.
