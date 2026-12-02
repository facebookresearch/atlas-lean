# Tree-adjoining grammar

Tree-adjoining grammars rewrite trees rather than strings. Their characteristic operation, adjoining, inserts an auxiliary tree into the middle of another tree. This lets a grammar state a dependency locally inside one elementary tree and stretch it over unbounded distances, for example the cross-serial dependencies of Dutch subordinate clauses.

**Definition.** A *tree-adjoining grammar* is a quintuple $G = (\Sigma, NT, I, A, S)$, where:

1. $\Sigma$ is a finite set of terminal symbols and $NT$ a finite set of nonterminal symbols, with $\Sigma \cap NT = \emptyset$, and $S \in NT$ is the start symbol;
2. $I$ is a finite set of finite *initial trees*. Their interior nodes are labelled by nonterminals. Their frontier nodes are labelled by terminals or by nonterminals, and every nonterminal frontier node is marked for substitution;
3. $A$ is a finite set of finite *auxiliary trees*. Their interior nodes are labelled by nonterminals. Exactly one nonterminal frontier node, the *foot*, is not marked for substitution, and the foot carries the same label as the root. All other nonterminal frontier nodes are marked for substitution.

The trees of $I \cup A$ are the *elementary trees*. Trees are combined by two operations.

- *Adjoining* $\beta \in A$ with root label $X$ at a node $\eta$ labelled $X$ of a tree $\gamma$, where $\eta$ is not marked for substitution: excise the subtree $t$ of $\gamma$ rooted at $\eta$, identify the root of $\beta$ with $\eta$, and attach $t$ at the foot of $\beta$.
- *Substitution* at a frontier node marked for substitution replaces that node by a tree derived from an initial tree whose root carries the node's label.

Each node of an elementary tree at which adjoining is allowed may carry one *adjoining constraint*: selective adjunction $SA(T)$, under which only trees of $T \subseteq A$ may be adjoined there and adjoining is optional; null adjunction $NA = SA(\emptyset)$; or obligatory adjunction $OA(T)$, under which a tree of $T$ must be adjoined there. The *tree set* $T(G)$ consists of the completed trees, those with no substitution node left on the frontier, that are derived from an initial tree with root label $S$. The *string language* $L(G)$ is the set of their yields. Without substitution and without constraints one recovers the original tree-adjoining grammars. Adding substitution does not change the class of string languages.

**Example.** Let $\alpha$ be the initial tree $S(e)$. Let $\beta$ be the auxiliary tree whose root $S_{NA}$ has children $a$, $S$ and $d$, where the middle $S$ has children $b$, $S^{*}_{NA}$ and $c$, and $S^{*}_{NA}$ is the foot. Adjoining $\beta$ at the root of $\alpha$ gives $abecd$. Adjoining again at the unconstrained inner $S$ gives $aabbeccdd$. The trees obtained by $k \ge 1$ adjunctions yield exactly the strings $a^k b^k e c^k d^k$, so the language $\{a^n b^n e c^n d^n : n \ge 1\}$, which is not context-free, is generated in this way.

**Established properties.** The class of tree-adjoining languages (TALs) strictly contains the context-free languages and is strictly contained in the indexed languages. TALs are semilinear and form a full abstract family of languages. They satisfy a pumping lemma, are recognized exactly by embedded pushdown automata, and can be recognized in $O(n^6)$ time. The language $\{a^n b^n c^n d^n e^n : n \ge 1\}$ is not a TAL. The path set of $T(G)$ is a context-free language.

## Depends on

- [Context-free languages](../../context-free-languages/grammars-and-pushdown-automata/context-free-languages.md)

## Proof depends on

None.

## Sources

- A. K. Joshi and Y. Schabes, "Tree-adjoining grammars", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, Vol. 3: *Beyond Words*, Springer, 1997, 69–123, [doi:10.1007/978-3-642-59126-6_2](https://doi.org/10.1007/978-3-642-59126-6_2). Section 2: Definition 2.1, the definitions of adjoining and substitution, Section 2.1 (adjoining constraints SA, NA, OA), Section 2.3 (tree set, string language and the list of established properties), Example 2.2 and the remark following it.
