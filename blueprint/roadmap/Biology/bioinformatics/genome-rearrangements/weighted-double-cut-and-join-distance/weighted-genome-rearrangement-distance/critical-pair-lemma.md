# Critical-pair lemma

This page concerns rewriting systems on words over a set $S$. Confluence means that all ways of rewriting a word can be brought back together. The page asks how confluence of a terminating system can be checked by examining only the overlaps of rule left-hand sides.

**Setting.** Let $S$ be a set, for example a set of allowed rearrangements. Let $S^*$ be the set of all words (finite sequences) over $S$, including the empty word. A rewriting system is a set of rules $l \to r$ with $l, r \in S^*$. Under a rule $l \to r$, a word $ulv$ rewrites to $urv$ for all $u, v \in S^*$. Write $x \to^* y$ if $x$ rewrites to $y$ in zero or more steps. The system is terminating if there is no infinite sequence of words $w_0 \to w_1 \to w_2 \to \cdots$. It is confluent if, for all $u, v, w \in S^*$ with $u \to^* v$ and $u \to^* w$, there is some $x \in S^*$ with $v \to^* x$ and $w \to^* x$.

**Critical pairs.** The left-hand sides of two rules (possibly the same rule) can overlap in two ways. In a suffix–prefix overlap, the rules are $u_1a \to v_1$ and $au_2 \to v_2$ with $u_1, u_2, v_1, v_2, a \in S^*$ and $a$ non-empty, so a non-empty suffix of one left-hand side is a prefix of the other. The word $u_1au_2$ then rewrites both to $v_1u_2$ and to $u_1v_2$. In an inclusion overlap, the rules are $u_1au_2 \to v_1$ and $a \to v_2$ with $a$ non-empty and distinct rules, so one left-hand side occurs inside the other. The word $u_1au_2$ then rewrites both to $v_1$ and to $u_1v_2u_2$. In each case the two words form a critical pair. The pair resolves if there is a word $w$ with $\to^*$ steps from each of the two words to $w$. The source defines critical pairs by suffix–prefix overlaps only. This page also includes inclusion overlaps, because without them the lemma fails: the terminating system $abc \to x$, $b \to y$ has no unresolved suffix–prefix pair, but $abc$ rewrites to the distinct irreducible words $x$ and $ayc$.

**Lemma.** A terminating rewriting system is confluent if and only if all its critical pairs resolve, that is, all overlaps of rule left-hand sides rewrite to a common word.

## Sources

- S. Bhatia, A. Egri-Nagy, S. Serdoz, C. E. Praeger, V. Gebhardt and A. Francis, "A path-deformation framework for determining weighted genome rearrangement distance", arXiv:2008.05560 (2020), Theorem 5.6 (credited there to F. Baader and T. Nipkow, *Term Rewriting and All That*, Cambridge University Press, 1999, Lemma 2.7.2), <https://doi.org/10.48550/arXiv.2008.05560>.
