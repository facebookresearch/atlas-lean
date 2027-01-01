# Escape characterizes path-query nondeterminacy

Let $\Sigma$ be a finite alphabet and $\Sigma^+$ its set of nonempty words. Let $\mathcal Q$ be a finite family of finite languages contained in $\Sigma^+$ and let $Q_0\subseteq\Sigma^+$ be finite. In particular, no view or target language contains the empty word. A language matches a vertex pair in a directed edge-labeled graph when some directed walk between them spells a word of the language.

Make two disjoint copies of the alphabet, with labels $G(s)$ and $R(s)$ for each $s\in\Sigma$. For a word or language, $G$ and $R$ rename every letter using the corresponding copy. For each $L\in\mathcal Q$, impose the two requests $G(L)\to R(L)$ and $R(L)\to G(L)$. A request $X\to Y$ is outstanding at $(u,v)$ if an $X$-walk joins $u$ to $v$ but no $Y$-walk does. In a graph with no outstanding requests the two single-color graphs, taken on the same vertex set and with their labels renamed back to $\Sigma$, give identical answers to all the views.

In $\operatorname{Escape}(Q_0,\mathcal Q)$, Fugitive first chooses $w\in Q_0$ and takes as the initial graph a green path spelling $G(w)$ from a vertex $a$ to a distinct vertex $b$, with distinct internal vertices. If $Q_0$ is empty, Fugitive has no opening move and no winning strategy. At each successor stage, Crocodile picks an outstanding request $X\to Y$ at some pair $(u,v)$. Fugitive chooses a word of $Y$ and adds a path spelling it from $u$ to $v$, with fresh internal vertices. At a limit stage take the union of the earlier positions; a position with no outstanding request stays fixed. The final stage is $\omega^2$, where $\omega$ is the first infinite ordinal. Fugitive wins if the final graph contains no walk from $a$ to $b$ labeled by a word of $R(Q_0)$.

**Lemma.** The views $\mathcal Q$ fail to determine $Q_0$ over all graphs, finite or infinite, if and only if Fugitive has a winning strategy in $\operatorname{Escape}(Q_0,\mathcal Q)$.

## Proof

From a counterexample to determinacy, form a single red–green graph $M$ by taking one graph in green and the other in red. If their vertex sets differ, first add isolated vertices to bring them to a common vertex set; this does not change any answers because only nonempty words are used. Swap the colors if necessary to obtain a green $Q_0$ witness and no red $Q_0$ witness at the same pair. Fugitive opens with a path that maps to the green witness, sending $a,b$ to its endpoints, which need not be distinct in $M$. Maintain a label-preserving homomorphism from the current position to $M$. An $X$-walk witnessing a request maps to an $X$-walk in $M$, so agreement on the views gives a $Y$-walk between the images of its endpoints. Since its word has positive length, Fugitive can copy that word with fresh internal vertices and extend the map by sending each new vertex to its corresponding vertex on the witness walk. At limit stages take the union of the compatible maps. A forbidden red walk in the final position would map to one in $M$, so this strategy wins.

Conversely, play Crocodile fairly against a winning strategy. At each finite stage, enqueue newly outstanding requests and service the oldest request still outstanding. Each finite position has only finitely many requests, and a fulfilled request cannot become outstanding again because no edges are deleted. Thus each request enqueued at a finite stage is eventually satisfied. Any antecedent walk in the union at stage $\omega$ uses finitely many edges and so was already present at a finite stage. Hence that union satisfies all the requests and stays fixed through stage $\omega^2$. Its two single-color graphs agree on the views but disagree on $Q_0$ at $(a,b)$: the opening gives the green witness and the winning condition excludes a red one. This argument does not assert that the final graph is finite.

## Depends on

- [Determinacy of a query by views](determinacy-of-a-query-by-views.md)
- [Language denoted by a regular expression](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/is-regex-denoted.md)

## Proof depends on

- [Homomorphism theorem for conjunctive queries with constants](../conjunctive-queries/cores-and-minimization/homomorphism-theorem-for-conjunctive-queries-with-constants.md)

## Sources

- Grzegorz Głuch, Jerzy Marcinkowski and Piotr Ostropolski-Nalewaja, *The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*, ICDT 2019, <https://doi.org/10.4230/LIPIcs.ICDT.2019.15>. In <https://arxiv.org/html/1808.07767v2>, Section 4.1 and Lemma 4.1 (red–green counterexamples), Section 4.2 and Lemma 4.2 (Escape), and Section 4.3, Lemmas 4.3–4.4 (extending the homomorphism).
