# Reducible-arc characterization in overlap graphs

In the overlap graph of a set of reads, some arcs are redundant because another path spells the same string. This page asks how such reducible arcs can be recognized by looking only at the arcs that enter the same read.

**Definitions.** Let $R$ be a substring-free set of reads (strings over $\{A,C,G,T\}$), that is, no read of $R$ is a substring of another read of $R$. Throughout, $r_h$, $r_i$ and $r_j$ denote reads of $R$. Two reads $r_i,r_j$ *overlap* if a nonempty suffix $ov_{i,j}$ of $r_i$ equals a prefix of $r_j$; write $r_i=lx_{i,j}\,ov_{i,j}$ and $r_j=ov_{i,j}\,rx_{i,j}$, with left extension $lx_{i,j}$ and right extension $rx_{i,j}$. The reverse $S^{\mathrm{rev}}$ of a string $S$ is $S$ read from its last character to its first, and a proper prefix of $S$ is a prefix of $S$ that is shorter than $S$.

- The **overlap graph** $G_O=(R,A)$ has an arc $(r_i,r_j)$ labeled $lx_{i,j}$ for every overlapping pair. The *assembly* of a path $r_{i_1},\dots,r_{i_k}$ is $lx_{i_1,i_2}\cdots lx_{i_{k-1},i_k}\,r_{i_k}$, which equals $r_{i_1}\,rx_{i_1,i_2}\cdots rx_{i_{k-1},i_k}$.
- An arc $(r_i,r_j)$ is **reducible** if another path from $r_i$ to $r_j$ has the same assembly $lx_{i,j}r_j$. Removing all reducible arcs gives the **string graph** $G_S$ (Myers).

**Lemma.** An arc $(r_i,r_j)$ of $G_O$ is reducible if and only if there is another arc $(r_h,r_j)$ entering $r_j$ such that the reversed left extension $lx^{\mathrm{rev}}_{h,j}$ is a proper prefix of $lx^{\mathrm{rev}}_{i,j}$.

## Sources

- Paola Bonizzoni, Gianluca Della Vedova, Yuri Pirola, Marco Previtali, Raffaella Rizzi, "An External-Memory Algorithm for String Graph Construction", arXiv:1405.7520 (2014), Lemma 26, <https://doi.org/10.48550/arXiv.1405.7520>.
