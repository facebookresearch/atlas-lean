# Bagan-Bonifati-Groz: trichotomy for regular simple path queries

For every fixed regular language, evaluating regular simple path queries on edge-labelled graphs is in AC0 if the language is finite, NLOGSPACE-complete if it is infinite and belongs to an explicit class trC, and NP-complete otherwise.

**Theorem (Bagan, Bonifati and Groz, 2020).** Fix a finite alphabet $\Sigma$. A *graph* is a finite directed graph whose edges are labelled by letters of $\Sigma$. A path $v_0, v_1, \dots, v_m$ ($m \ge 0$) is *simple* if its nodes are pairwise distinct, and it matches $L \subseteq \Sigma^*$ if its label, the word of its edge labels, is in $L$; the empty path at $v_0$ (so $x = y$) matches iff $\varepsilon \in L$. For a regular language $L$, let $\mathrm{RSPQ}(L)$ be the problem: given a graph $G$ and nodes $x, y$, is there a simple path from $x$ to $y$ matching $L$? For $i \ge 0$ let $\mathsf{trC}(i)$ be the class of regular languages $L$ such that for all words $w_\ell, w_m, w_r \in \Sigma^*$ and all nonempty words $w_1, w_2 \in \Sigma^+$,

$$
w_\ell\, w_1^{i}\, w_m\, w_2^{i}\, w_r \in L \implies w_\ell\, w_1^{i}\, w_2^{i}\, w_r \in L,
$$

and let $\mathsf{trC} = \bigcup_{i \ge 0} \mathsf{trC}(i)$. Then, in data complexity ($L$ fixed, $G$, $x$, $y$ the input):

1. if $L$ is finite, $\mathrm{RSPQ}(L)$ is in $\mathsf{AC}^0$;
2. if $L$ is infinite and $L \in \mathsf{trC}$, $\mathrm{RSPQ}(L)$ is $\mathsf{NL}$-complete;
3. if $L \notin \mathsf{trC}$, $\mathrm{RSPQ}(L)$ is $\mathsf{NP}$-complete.

Moreover, the problem of deciding, for a regular language given as input, whether it belongs to $\mathsf{trC}$ is $\mathsf{NL}$-complete when the language is given by a DFA and $\mathsf{PSPACE}$-complete when it is given by an NFA or a regular expression.

## Expansion

For a language outside $\mathsf{trC}$ the defining implication fails for arbitrarily large $i$, and the witnesses are used to build gadgets reducing the two disjoint paths problem or the even simple path problem to $\mathrm{RSPQ}(L)$. For $L \in \mathsf{trC}$, an automaton characterization (a condition on pairs of states of the minimal DFA lying on loops) shows that a shortest walk with label in $L$ can be turned into a simple path in $L$ after removing boundedly many loops, so a logarithmic-space search over boundedly many guessed path segments decides the problem. Finite languages need only paths of bounded length, definable in first-order logic.

Key unstated prerequisites needed before this node is ready for formalization:

- The classes $\mathsf{trC}(i)$ and their characterization by the minimal automaton.
- The logspace algorithm guessing a bounded number of path segments for languages in $\mathsf{trC}$.
- The $\mathsf{NP}$-hardness gadgets derived from violations of the $\mathsf{trC}$ condition.

## Depends on

- [Graph databases and regular path queries](../../datalog/graph-databases-and-regular-path-queries.md)
- [The class $\mathsf{AC}^0$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ac0.md)
- [The complexity class NL](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nl.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial space for decision problems](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [Graph databases and regular path queries](../../datalog/graph-databases-and-regular-path-queries.md)
- [The class $\mathsf{AC}^0$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ac0.md)
- [The complexity class NL](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nl.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial space for decision problems](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)

## Sources

- G. Bagan, A. Bonifati and B. Groz, "A trichotomy for regular simple path queries on graphs", Journal of Computer and System Sciences 108 (2020), pp. 29–48, [doi:10.1016/j.jcss.2019.08.006](https://doi.org/10.1016/j.jcss.2019.08.006) (definition of the classes trC(i) and the trichotomy theorem, Section 3).
- G. Bagan, A. Bonifati and B. Groz, "A trichotomy for regular simple path queries on graphs", arXiv preprint of the paper above, [https://arxiv.org/abs/1212.6857](https://arxiv.org/abs/1212.6857) (Definition 1, Theorem 2 and Theorem 3).
