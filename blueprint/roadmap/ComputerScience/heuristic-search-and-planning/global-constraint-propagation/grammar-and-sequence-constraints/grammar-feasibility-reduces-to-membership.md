# GRAMMAR feasibility reduces to membership

This page asks how deciding whether a GRAMMAR constraint has any solution (detecting disentailment) relates to deciding whether a single word belongs to a context-free language. Feasibility asks whether a context-free language meets a Cartesian product language. The page treats grammars in Greibach normal form.

Use the [GRAMMAR constraint](grammar-constraint.md). A grammar $G=\langle N,T,P,S\rangle$ has nonterminals $N$, terminals $T$ (an alphabet of $|T|$ symbols), productions $P$ and start symbol $S$. Its language $L(G)$ is the set of terminal strings derivable from $S$. $\mathrm{GRAMMAR}(G,[X_1,\dots,X_n])$ holds for an assignment of the variables $X_1,\dots,X_n$ iff the string that the assignment forms belongs to $L(G)$. For finite sets $D_1,\dots,D_n$, the Cartesian product language is $L(R_{D_1,\dots,D_n})=\{a_1a_2\cdots a_n : a_1\in D_1,\dots,a_n\in D_n\}$. So $\mathrm{GRAMMAR}(G,[X_1,\dots,X_n])$ with domains $D_1,\dots,D_n$ has a solution iff $L(G)\cap L(R_{D_1,\dots,D_n})\ne\emptyset$. Grammars have no empty productions, and $|G|=\sum_{A\to\alpha}|A\alpha|$, summed over the productions. A grammar is in [Greibach normal form](../../../../TheoryOfComputation/context-free-languages/grammars-and-pushdown-automata/greibach-normal-form/is-greibach-normal-form.md) when every production has the form $A\to a\alpha$ with $a$ a terminal and $\alpha$ a string of nonterminals.

**Theorem.** Let $G=\langle N,T,P,S\rangle$ be a grammar in Greibach normal form (the form the source's construction uses) and $L(R_{D_1,\dots,D_n})$ a Cartesian product language. In $O(|G|+|T|^2)$ time one can construct a grammar $G'$, and in $O(n|T|)$ time a word $s$ of length $n|T|$, such that $s\in L(G')$ iff $L(G)\cap L(R_{D_1,\dots,D_n})\ne\emptyset$. The construction is linear in $n$ once the grammar and the alphabet are fixed; it is not linear jointly in the grammar and the string. So detecting disentailment of GRAMMAR can be done with any membership algorithm on a word of length $n|T|$. This concerns feasibility only. It says nothing about pruning values, and it does not make propagation faster than the $O(|G|n^3)$ CYK-based propagators.

## Depends on

- [GRAMMAR and REGULAR constraints](grammar-constraint.md): the constraint, Cartesian product languages and grammar size.
- [Greibach normal form](../../../../TheoryOfComputation/context-free-languages/grammars-and-pushdown-automata/greibach-normal-form/is-greibach-normal-form.md): the input form in the reduction.

## Proof depends on

None.

## Expansion

The source gives only a sketch. Encode each position $i$ by a bitmap of length $|T|$ that marks the terminals of $D_i$, and let $s$ be the concatenation of the $n$ bitmaps. Add $B\to0\mid1$. For the $j$-th terminal, add a nonterminal $T_j\to B^{j-1}1B^{|T|-j}$ that accepts the bitmaps with a 1 in position $j$. Then replace each production $A\to a\alpha$, where $a$ is the $j$-th terminal, by $A\to T_j\alpha$.

The source adds a remark that is not part of the statement: through this reduction, Lee's connection between context-free parsing and Boolean matrix multiplication suggests an $O(n^{2.4})$ disentailment test with fast matrix multiplication.

## Sources

- G. Katsirelos, S. Maneth, N. Narodytska and T. Walsh, "Restricted global grammar constraints", *Principles and Practice of Constraint Programming – CP 2009*, Lecture Notes in Computer Science 5732 (2009), 501–508, doi:10.1007/978-3-642-04244-7_40. Theorem 2 with its proof sketch, §3 of arXiv:0906.5233v1, [https://arxiv.org/abs/0906.5233v1](https://arxiv.org/abs/0906.5233v1).
