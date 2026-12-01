# Signed cyclic reversal distance and Euler genus

**Setting.** A *signed cyclic permutation* (sc-permutation) $\pi$ of $\{1,\dots,n\}$ is a cyclic arrangement of the elements, each carrying a sign; it models a circular single-chromosome genome with gene orientations. An *sc-reversal* reverses the order and flips the signs of a cyclic interval. The sc-reversal distance $d^c(\pi,I)$ is the least number of sc-reversals turning $\pi$ (or its flip) into the identity $I=(1,\dots,n)$ (or its flip).

Identify $\pi$ with a two-vertex embedding scheme: $n$ edges joining two vertices, rotation $I$ at one vertex, the mirror of $\pi$ at the other, and edge signatures given by the signs. Let $e(\pi)=n$ be its number of edges, $f(\pi)$ its number of faces, and $eg(\pi)=e(\pi)-f(\pi)$ its Euler genus. Call $i,i+1$ a *reversible pair* if they have opposite signs, and $\pi$ *non-orientable* if it has elements of both signs. Two elements are *homotopic* if they are both positive and appear consecutively in increasing order, $(i,i+1)$, or both negative and appear consecutively in decreasing order, $(\overline{i+1},\overline{i})$. The *flip* of $\pi$ mirrors the cyclic order and changes the sign of every element (a flip of the embedding scheme at one vertex); $\pi$ and its flip are equivalent. A *positive block* is a cyclic interval $(\pi_i,\dots,\pi_j)$ of positive elements with $\pi_i<\pi_j$ containing exactly the integers of $[\pi_i,\pi_j]$; a *negative block* is a cyclic interval $(\pi_i,\dots,\pi_j)$ of negative elements with $|\pi_i|>|\pi_j|$ containing exactly the absolute values in $[|\pi_j|,|\pi_i|]$; a block is *trivial* if it is sorted, i.e. of the form $(l,l+1,\dots,m)$ or $(\overline m,\overline{m-1},\dots,\overline l)$. Given a reversible pair $(i,i+1)$ and an sc-reversal $\sigma$ making $i$ and $i+1$ homotopic, the *score* of $(i,i+1)$ is the number of reversible pairs of $\pi\cdot\sigma$ (it does not depend on which of the two possible $\sigma$ is used).

**Theorem (Bafna–Pevzner bound from Euler's formula).** For every sc-permutation,

$$d^c(\pi,I)\ \ge\ e(\pi)-f(\pi)=eg(\pi).$$

**Lemma (progress).** If $(i,i+1)$ is a reversible pair and $\sigma$ is an sc-reversal making $i$ and $i+1$ homotopic (adjacent and consistently oriented), then $eg(\pi\cdot\sigma)=eg(\pi)-1$.

**Theorem (exactness for reduced non-orientable permutations).** If $\pi$ is non-orientable and reduced, meaning that it has no non-trivial block (the hypothesis of Theorem 4.2 in the arXiv v2 of the source; the later v3 phrases it as the portions tree of the embedding scheme having a single vertex), then

$$d^c(\pi,I)=eg(\pi),$$

and a Hannenhalli–Pevzner type algorithm, repeatedly reversing a reversible pair of highest score in the interleaving graph, produces an optimal sorting sequence. Without these hypotheses the inequality can be strict, for instance for the embedding schemes of Theorem 1.3 of the source (exactly one non-trivial positive block and one non-trivial negative block) and for the example of its Figure 3.

## Expansion

A sorting sequence of length $d$ draws the two-vertex scheme on a cylinder: each element traces an $x$-monotone arc between the two vertices, and each reversal is realized by gluing one cross-cap where the reversed arcs cross. This yields a drawing with $d$ cross-caps, i.e. an embedding in a non-orientable surface of Euler genus at most $d$, so $d\ge eg(\pi)$ by Euler's formula $2-eg=2-e+f$. Reversing a reversible pair into homotopic position merges two faces' worth of boundary, lowering $eg$ by exactly one; the remaining difficulty is to avoid creating non-trivial blocks, which contain no reversible pair; the highest-score rule guarantees that the new sc-permutation is again non-orientable without non-trivial blocks (Lemma 4.3), so in the reduced non-orientable case every step makes progress. The same correspondence shows that Mohar's conjecture (degenerate crossing number equals non-orientable genus) is a statement about such perfect cross-cap drawings.

## Sources

- Niloufar Fuladi, Alfredo Hubard, Arnaud de Mesmay, "Degenerate crossing number and signed reversal distance", arXiv:2308.10666: Section 2.4 (sc-reversals and cross-cap drawings), Section 4.1 (Bafna–Pevzner inequality from Euler's formula, its strictness for the schemes of Theorem 1.3 and Figure 3, and the progress Lemma 4.1), Theorem 4.2 and Lemma 4.3 (exactness for reduced non-orientable sc-permutations), Section 4.3 (interleaving graph), Section 3, Theorem 1.3 and Corollary 1.4 (schemes without perfect cross-cap drawings). <https://doi.org/10.48550/arXiv.2308.10666> Published version: Graph Drawing and Network Visualization (GD 2023), Lecture Notes in Computer Science 14465 (2023) 95–109, <https://doi.org/10.1007/978-3-031-49272-3_7>.
