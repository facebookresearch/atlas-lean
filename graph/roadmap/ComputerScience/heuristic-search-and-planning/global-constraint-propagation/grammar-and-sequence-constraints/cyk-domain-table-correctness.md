# The CYK table invariant for position domains

Let $H$ be a finite context-free grammar with only lexical rules $A\to a$, unit rules $A\to B$, and binary rules $A\to BC$, where uppercase symbols are nonterminals and $a$ is a terminal. Let $n\ge1$ and let $D_1,\ldots,D_n$ be finite sets of symbols allowed at the respective positions. For integer boundaries $0\le i<j\le n$, the span $(i,j)$ covers positions $i+1,\ldots,j$.

Compute a set $V[i,j]$ of nonterminals for each span, in order of increasing length $j-i$:

- On a span of length one, seed the set with each $A$ having a lexical rule $A\to a$ with $a\in D_j$.
- On a longer span, seed the set with each $A$ having a binary rule $A\to BC$ and an integer split $i<k<j$ with $B\in V[i,k]$ and $C\in V[k,j]$.
- In either case, close the seeds under the operation of adding $A$ whenever $A\to B$ is a unit rule and $B$ is already in the set. Take the least set closed under this operation.

**Lemma.** For every span $(i,j)$ and every nonterminal $A$ of $H$, one has $A\in V[i,j]$ if and only if $A$ derives some terminal word $a_{i+1}\cdots a_j$ in $H$ with $a_\ell\in D_\ell$ for every $i<\ell\le j$.

## Depends on

- [GRAMMAR and REGULAR constraints](grammar-constraint.md): terminal yields of context-free derivations and the product of the position domains.

## Proof depends on

No additional results are needed beyond induction on the span length and reachability in the finite unit-rule graph.

## Proof

A lexical seed yields an allowed letter. A binary seed combines the two shorter yields given by the induction hypothesis; their positions are disjoint and together fill the span. A unit rule can prepend one derivation step without changing the yield. Thus every entry added to the least closure has a witnessing derivation.

Conversely, consider a finite parse of a word allowed on the span. Follow the initial chain of unit rules until the first lexical or binary rule. A lexical rule gives a seed on a span of length one. At a binary rule, the two child yields have positive lengths and determine a split; the induction hypothesis puts both children in their shorter cells. This again gives a seed, and closure traces the initial unit chain back to $A$. Unit cycles create no entries without a seed: the closure is exactly reverse reachability from the seeds in the graph with edges $A\to B$ for unit rules.

## Sources

- G. Katsirelos, S. Maneth, N. Narodytska, and T. Walsh, [Restricted Global Grammar Constraints](https://arxiv.org/html/0906.5233v1), CP 2009, §2 for production forms and §4, first stage of the proof of Theorem 4.1, for the bottom-up domain table. The unit-rule closure makes explicit how to compute the same invariant when unit rules are retained.
