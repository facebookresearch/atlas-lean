# The reasonable removing space of a set of leaves

Let $\delta(a,b)$ be the distances between the leaves of a set $L$ (in the source, the path lengths between the leaves of an unrooted tree with nonnegative branch lengths). For a finite set $A$ of leaves, the **diameter** $\mathrm{diam}(A)$ is the largest of $0$ and the distances $\delta(a,b)$ with $a, b \in A$, and the **diameter set** $D(A)$ is the set of the leaves $a \in A$ with $\delta(a,x) = \mathrm{diam}(A)$ for some leaf $x \in A$ other than $a$.

**The reasonable removing space.** Removing a leaf of $D(A)$ is a **reasonable removal**. For $i \ge 0$, the **reasonable $i$-removing space** $S_i(A)$ is the set of the sets $\{x_1, \dots, x_i\}$ of leaves of $A$ such that $x_j \in D(A \setminus \{x_1, \dots, x_{j-1}\})$ for $j = 1, \dots, i$: a chain of reasonable removals. Recursively, $S_0(A) = \{\emptyset\}$, and $S_{i+1}(A)$ is the set of the sets $\{x\} \cup Q$ with $x \in D(A)$ and $Q \in S_i(A \setminus \{x\})$.

## Sources

- U. Mai and S. Mirarab, "TreeShrink: fast and accurate detection of outlier long branches in collections of phylogenetic trees", BMC Genomics 19 (Suppl 5) (2018), 272, Methods, Proposition 1, Theorems 1–3, Corollaries 1–2 and Proposition 2, <https://doi.org/10.1186/s12864-018-4620-2>, PMCID: PMC5998883. The diameter set here uses pairs of distinct leaves; the source allows a leaf paired with itself.
