# Cluster membership of irreducible arcs in FSG

This page concerns the reduction phase of the FSG string graph algorithm, which processes arc-sets in clusters of common extension suffixes. It asks in which clusters an irreducible arc appears and how often the arc is output.

**Setting.** Let $R$ be a set of $n$ reads of length $m$ over a constant alphabet $\Sigma$, each terminated by a sentinel. Read $r_i$ *overlaps* $r_j$ if a nonempty suffix $\beta$ of $r_i$ is a prefix of $r_j$: $r_i = \alpha\beta$, $r_j = \beta\gamma$. Here $\beta$ is the overlap, and $\alpha$ the left extension of $r_j$. The left extension $\alpha$ is the *extension* of the arc $(r_i,r_j)$ of the overlap graph. An arc $(r_1,r_3)$ is **transitive** if some arc $(r_2,r_3)$ has an extension that is a suffix of the extension of $(r_1,r_3)$. An arc is **irreducible** if it is not transitive. As usual, $R$ is assumed substring-free: no read is a substring of another.

**Arc-sets and clusters.** Write $\varepsilon$ for the empty string. For a string $\alpha$, $\alpha[i:]$ is its suffix that starts at its $i$-th character, and $|\alpha|$ is its length. Write $R_P(\beta)$ for the reads with prefix $\beta$. For strings $\alpha$, $\beta \ne \varepsilon$ and a set $X\subseteq R_P(\beta)$, the arc-set $ARC(\alpha,\alpha\beta,X)$ is the set of pairs $(r_1,r_2)$ with $r_1\in R$, $\alpha\beta$ a suffix of $r_1$, $\beta$ a prefix of $r_2$ and $r_2 \in X$. Here $\alpha$ is its extension and $X$ its destination set. The arc-set is *terminal* if $\alpha\beta$ is a read.

The reduction phase starts from the cluster $C(\varepsilon)$ of basic arc-sets $ARC(\varepsilon,\varepsilon\beta,R_P(\beta))$, one for each overlap $\beta$. A cluster $C(\alpha)$ is the set of arc-sets with extension $\alpha$ that the phase processes together. In $C(\alpha)$, the arcs of each terminal arc-set are output, and its destination reads are removed from the other arc-sets of the cluster. Each remaining arc-set is then extended to an arc-set with extension $c\alpha$, for each character $c$, which forms the cluster $C(c\alpha)$. An arc is *produced in* a cluster if it belongs to an arc-set of that cluster.

**Lemma.** In the reduction phase of the FSG algorithm, each irreducible arc with extension $\alpha$ is produced in exactly the $|\alpha| + 1$ clusters $C(\alpha), C(\alpha[2:]),\dots,C(\varepsilon)$ and output once.

## Expansion

Extending the left extension one character at a time ($\alpha \to c\alpha$) moves through the clusters.

## Sources

- Paola Bonizzoni, Gianluca Della Vedova, Yuri Pirola, Marco Previtali and Raffaella Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587 (2016), Section 3, Lemma (label lemma:produced-arcs), <https://doi.org/10.48550/arXiv.1604.03587>.
