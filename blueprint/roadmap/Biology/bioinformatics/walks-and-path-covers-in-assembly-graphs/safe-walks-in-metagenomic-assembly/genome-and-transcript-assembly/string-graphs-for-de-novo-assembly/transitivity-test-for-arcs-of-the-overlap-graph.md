# Transitivity test for arcs of the overlap graph

This page concerns the overlap graph of a set of sequencing reads. It asks when one of its arcs is transitive (redundant), so that the arc can be dropped from the string graph. The answer is given in terms of a third read and of the correct arc-sets used by the FSG construction.

**Setting.** Let $R$ be a set of $n$ reads of length $m$ over a constant alphabet $\Sigma$, each terminated by a sentinel. An *input read* is a read of $R$. Read $r_i$ *overlaps* $r_j$ if a nonempty suffix $\beta$ of $r_i$ is a prefix of $r_j$: $r_i = \alpha\beta$, $r_j = \beta\gamma$. Here $\beta$ is the overlap, $\gamma$ the right extension of $r_i$, and $\alpha$ the left extension of $r_j$. The left extension $\alpha$ is the *extension* (label) of the arc $(r_i,r_j)$. The **overlap graph** has an arc $(r_i,r_j)$ for each overlap. An arc $(r_1,r_3)$ is **transitive** (redundant) if some arc $(r_2,r_3)$ has an extension that is a suffix of the extension of $(r_1,r_3)$. An arc is **irreducible** if it is not transitive. As usual, $R$ is assumed substring-free: no read is a substring of another.

**Arc-sets.** Write $\varepsilon$ for the empty string. Write $R_S(\omega)$ and $R_P(\omega)$ for the reads with suffix, respectively prefix, $\omega$. For strings $\alpha$, $\beta \ne \varepsilon$ and a set $X\subseteq R_P(\beta)$, the arc-set $ARC(\alpha,\alpha\beta,X)$ is the set of pairs $(r_1,r_2)$ with $r_1\in R$, $\alpha\beta$ a suffix of $r_1$, $\beta$ a prefix of $r_2$ and $r_2 \in X$. Here $\alpha$ is its extension, $\beta$ its overlap and $X$ its destination set. It is **correct** if $X\supseteq\{r_2\in R_P(\beta): (r_1,r_2)\text{ is irreducible for some }r_1\in R_S(\alpha\beta)\}$, that is, every irreducible arc with overlap $\beta$ whose extension has suffix $\alpha$ ends in a read of $X$.

**Lemma.** An arc $(r_1,r_2)$ with overlap $\beta$ is transitive iff $r_1 = \gamma\alpha\beta$ and $r_2 = \beta\delta\eta$ for nonempty $\alpha,\gamma,\delta,\eta$, and some input read $r_3 = \alpha\beta\delta$ makes $(r_3,r_2)$ an irreducible arc of a nonempty correct arc-set $ARC(\alpha,\alpha\beta\delta,X)$ for every $X \ni r_2$.

## Expansion

In the FSG algorithm, a destination read already reached by a shorter-extension irreducible arc (a terminal arc-set, one whose $\alpha\beta$ is a read) is removed from longer-extension arc-sets. This removal is the transitivity test above.

## Sources

- Paola Bonizzoni, Gianluca Della Vedova, Yuri Pirola, Marco Previtali and Raffaella Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587 (2016), Section 3, Lemma (label lemma:reduction-by-terminal), <https://doi.org/10.48550/arXiv.1604.03587>.
