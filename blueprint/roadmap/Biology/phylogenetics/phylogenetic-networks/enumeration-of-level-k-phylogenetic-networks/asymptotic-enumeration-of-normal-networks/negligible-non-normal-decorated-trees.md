# Negligible non-normal decorated trees

This page looks at what happens when $k$ extra arcs are placed between the edges of a rooted binary tree with $n$ labelled leaves. It asks how often the resulting digraph fails to be a normal network as $n$ grows with $k$ fixed.

**Definitions.** A rooted binary phylogenetic network on leaf set $[n] = \{1,\dots,n\}$ is a rooted acyclic digraph whose non-root, non-leaf vertices are tree vertices (in-degree 1, out-degree 2) or reticulation vertices (in-degree 2, out-degree 1). It is **tree-child** if every non-leaf vertex has a child that is a tree vertex or leaf, and **normal** if it is tree-child and has no shortcut (no arc $(u,v)$ with another directed path from $u$ to $v$). Let $r_n = (2n-3)!!$ be the number of rooted binary trees on $[n]$. Here $e$ is Euler's number, and $f(n) = O(g(n))$ means $f(n) \le C g(n)$ for a constant $C$.

**Tree decoration.** A $k$-fold decorated tree places, one at a time, $k$ new arcs $(p_i, p'_i)$ between subdivision points of the edges of a rooted binary tree $T$ (with a root edge). The resulting digraph is the subdivided tree together with the arcs from $p_i$ to $p'_i$; it may contain a directed cycle, so it need not be a phylogenetic network. For a fixed base tree there are

$$|S(T,k)| = \frac{(2n-1)(2n)\cdots(2n+2k-2)}{k!} \sim \frac{4^k n^{2k}}{k!}$$

such decorations, so in total $|S(n,k)| = r_n\,|S(T,k)| \sim \frac{2^{2k-1}\sqrt2}{k!}\big(\tfrac{2}{e}\big)^n n^{n+2k-1}$.

**Lemma.** For fixed $k$, the fraction of $k$-fold decorated trees whose resulting digraph is not a normal network tends to $0$ as $n \to \infty$; the exceptions (cycles, non-tree-child or shortcut configurations) number $O\big((2/e)^n n^{n+2k-3/2}\big)$.

## Expansion

Bad decorations are controlled through the induced subdivision tree spanned by the $2k$ attachment points, that is, the minimal subtree that contains them. Decorations whose induced tree has $\ell$ internal subdivision vertices are counted with exponential generating functions in $r(z) = 1 - \sqrt{1-2z}$. Singularity analysis at $z = 1/2$ shows that they contribute $O\big((2/e)^n n^{n+2k-1-\ell/2}\big)$. Cycles and violations of normality all force $\ell \ge 1$ or comparable savings.

## Sources

- M. Fuchs, M. Steel, Q. Zhang, "Asymptotic enumeration of normal and hybridization networks via tree decoration", Bulletin of Mathematical Biology (2025), Propositions 5 and 6, <https://doi.org/10.1007/s11538-025-01444-y>, PMCID PMC12058904.
