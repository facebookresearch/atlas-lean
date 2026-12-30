# Generalized arc consistency of GRAMMAR for linear grammars in quadratic time

A finite context-free grammar $G=(N,T,P,S)$ is **linear** if the right-hand side of each production contains at most one nonterminal. Here $N$ and $T$ are the nonterminal and terminal alphabets, $P$ is the set of productions, and $S\in N$ is the start symbol. No production has an empty right-hand side. Write $|G|=\sum_{A\to\alpha\in P}|A\alpha|$, where $|A\alpha|$ counts symbols on both sides of the production.

**Theorem.** Let $n\ge1$, and let distinct variables $X_1,\ldots,X_n$ have finite domains $D_1,\ldots,D_n$, respectively. There is a generalized arc consistency propagator for $\mathrm{GRAMMAR}(G,[X_1,\ldots,X_n])$ that reports failure if no word in $L(G)$ respects all the domains, and otherwise retains $a\in D_i$ exactly when some word $a_1\cdots a_n\in L(G)$ has $a_i=a$ and $a_j\in D_j$ for every $1\le j\le n$. For a nonempty production set the propagator takes $O(n^2|G|)$ table operations with indexed symbols and constant-time domain membership tests. Scanning explicit domain values to apply pruning adds $O(\sum_{i=1}^n|D_i|)$ time. If $P$ is empty, the propagator reports failure immediately.

## Depends on

- [GRAMMAR and REGULAR constraints](grammar-constraint.md): the language membership constraint on the sequence of values.
- [Generalized arc consistency](../generalized-arc-consistency.md): support for a domain value.

## Proof depends on

- [Linear-size CYK form for linear grammars](linear-grammar-cyk-form.md): a language-preserving conversion that gives each binary rule a child forced to yield one terminal.
- [The CYK table invariant for position domains](cyk-domain-table-correctness.md): computes the feasible nonterminals for each interval, including closure under unit rules.
- [CYK marking characterizes support for GRAMMAR](cyk-grammar-support-marking.md): identifies the values that occur in complete parses.

## Proof

Convert $G$ to the equivalent grammar $H$ in linear-size CYK form. Run the bottom-up feasibility pass and then the top-down support pass on $H$. Since $L(H)=L(G)$, the values supported by the two grammars are the same.

For a span with boundaries $i<j$, a binary production with a designated lexical left child can split only at $i+1$; one with a designated lexical right child can split only at $j-1$. A span of length one admits no binary split. Thus there is at most one candidate split per binary rule per span, rather than a scan over the interior boundaries. Lexical rules need only be tested on spans of length one. Unit rules keep the span unchanged: the bottom-up pass closes the set of feasible entries by reverse reachability on the unit-rule graph, and the top-down pass processes each marked entry at most once. Neither pass enumerates unit chains.

There are $n(n+1)/2$ nonempty spans. On each span the work of initializing entries, testing rule instances, and traversing unit edges is linear in the number of rules and the number of nonterminals appearing in those rules, with one extra entry for the start symbol if needed. Both counts are $O(|G|)$ for nonempty $P$. The same bound covers recording terminal supports, so the total table work is $O(n^2|G|)$. When $n=1$, only lexical rules and unit reachability are needed.

## Sources

- G. Katsirelos, S. Maneth, N. Narodytska, and T. Walsh, [Restricted Global Grammar Constraints](https://arxiv.org/html/0906.5233v1), CP 2009. See §2 for grammar size, §3, Definition 1, for the constraint, and §4, Theorem 4.1 and its proof, for quadratic-time propagation.
