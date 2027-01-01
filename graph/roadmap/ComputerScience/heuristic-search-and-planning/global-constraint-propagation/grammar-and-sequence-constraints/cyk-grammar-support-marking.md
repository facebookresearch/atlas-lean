# CYK marking characterizes support for GRAMMAR

Let $H$ be a finite context-free grammar with start symbol $S$ and only lexical rules $A\to a$, unit rules $A\to B$, and binary rules $A\to BC$. Here $A,B,C$ are nonterminals and $a$ is a terminal. Let $n\ge1$ and let $D_1,\ldots,D_n$ be finite sets of symbols allowed at the respective positions. For integers $0\le i<j\le n$, let $V[i,j]$ consist of the nonterminals that derive at least one terminal word respecting the domains at positions $i+1,\ldots,j$.

Start by marking the entry $(S,0,n)$ if $S\in V[0,n]$. For each marked entry $(A,i,j)$, process all of the following rule instances, processing each marked entry at most once:

- If $j=i+1$ and $A\to a$ is a lexical rule with $a\in D_j$, mark the value $a$ at position $j$.
- For each unit rule $A\to B$ with $B\in V[i,j]$, mark $(B,i,j)$.
- For each binary rule $A\to BC$ and integer $i<k<j$ with $B\in V[i,k]$ and $C\in V[k,j]$, mark both $(B,i,k)$ and $(C,k,j)$.

**Theorem.** For every $1\le\ell\le n$ and $a\in D_\ell$, the algorithm marks $a$ at position $\ell$ if and only if some word of $L(H)$ respects every domain and has letter $a$ at position $\ell$. If the root entry is absent there is no such full word, and the propagator reports failure. Otherwise, retaining only marked values enforces generalized arc consistency.

## Depends on

- [GRAMMAR and REGULAR constraints](grammar-constraint.md): satisfaction by a complete sequence of values.
- [Generalized arc consistency](../generalized-arc-consistency.md): every retained value must have a satisfying completion.

## Proof depends on

- [The CYK table invariant for position domains](cyk-domain-table-correctness.md): a feasible entry has a witnessing yield, and every subtree of a domain-compatible parse gives a feasible entry.

## Proof

The root, when present, has a complete domain-compatible parse. Inductively, each marked entry has an occurrence in some complete domain-compatible parse. To extend this witness along a processed rule, replace the subtree at the occurrence by that rule with compatible child parses from the table. Unit rules preserve the span, binary children cover disjoint intervals of the same span, and a lexical rule supplies an allowed letter. The replacement leaves the rest of the word untouched. In particular, each value mark has a complete witness.

Conversely, in any complete domain-compatible parse every node yields a word allowed on its span. The root is therefore marked, and whenever a node's entry is marked the algorithm processes the rule instance used at that node, including its actual split for a binary rule. Induction down the finite parse shows that each of its leaves gives a marked value. A visited flag suffices even with unit cycles, because every outgoing rule instance of a marked entry is processed on its first visit. Finally, every letter of a witnessing word is itself marked, so pruning all unmarked values at once preserves every retained value's witness.

## Sources

- G. Katsirelos, S. Maneth, N. Narodytska, and T. Walsh, [Restricted Global Grammar Constraints](https://arxiv.org/html/0906.5233v1), CP 2009, §3, Definition 1 and Proposition 1, and §4, second stage of the proof of Theorem 4.1. The paper attributes the underlying CYK propagator to Quimper and Walsh and to Sellmann, references [11] and [14].
