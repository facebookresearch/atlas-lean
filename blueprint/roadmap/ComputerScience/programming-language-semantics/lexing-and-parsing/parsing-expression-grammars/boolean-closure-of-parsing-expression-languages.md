# Boolean closure of parsing expression languages

This page asks how the languages of two parsing expression grammars over the same terminals combine. It asks which grammar, built from both rule sets, recognizes their intersection or their union, and which recognizes the complement of one of them.

A [parsing expression grammar](parsing-expression-grammars.md) $G$ has a set $V_T$ of terminals, a set of nonterminals, rules $A \leftarrow e$ and a start expression $e_S$. $V_T^*$ is the set of finite strings over $V_T$, and $L(G)$, the language $G$ recognizes, is the set of strings in $V_T^*$ on which $e_S$ succeeds. $V_T^* \setminus L(G)$ is the set of strings in $V_T^*$ that are not in $L(G)$. For expressions $e$ and $e'$:

- $e\,e'$ is the sequence: it runs $e$, then runs $e'$ on the rest of the input.
- $e / e'$ is ordered choice: it tries $e$, and tries $e'$ only if $e$ fails.
- $\&e$ succeeds, consuming no input, when $e$ succeeds, and fails otherwise.
- $!e$ succeeds, consuming no input, when $e$ fails, and fails otherwise.
- $\varepsilon$ is the empty expression, which succeeds and consumes nothing.

A grammar is complete if, on every input string, each of its expressions either succeeds or fails, so that it handles every input.

**Theorem.** Let $G_1$ and $G_2$ be parsing expression grammars over the same terminals with disjoint nonterminals and start expressions $e_S^1$ and $e_S^2$, and let $G'$ have both rule sets. With start expression $\&e_S^1\,e_S^2$, $G'$ recognizes $L(G_1) \cap L(G_2)$. If $G_1$ is complete, then with start expression $e_S^1 / e_S^2$ it recognizes $L(G_1) \cup L(G_2)$, and with start expression $!e_S^1$ it recognizes $V_T^* \setminus L(G_1)$.

Completeness of $G_1$ cannot be dropped: for $A \leftarrow A$, $L(G_1)$ is empty, but $!A$ and $A / \varepsilon$ handle no input, so they recognize the empty language rather than $V_T^*$.

## Depends on

- [Parsing expression grammars](parsing-expression-grammars.md)

## Proof depends on

None.

## Sources

- B. Ford, "Parsing expression grammars: a recognition-based syntactic foundation", *Proceedings of the 31st ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 2004)*, <https://bford.info/pub/lang/peg.pdf>, Section 3.4: the theorem on closure under union, intersection and complement.
