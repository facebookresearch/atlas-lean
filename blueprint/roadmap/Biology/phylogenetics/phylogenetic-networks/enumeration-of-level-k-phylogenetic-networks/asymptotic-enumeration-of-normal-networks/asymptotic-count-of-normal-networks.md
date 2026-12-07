# Asymptotic count of normal networks

This page asks how many normal phylogenetic networks there are with $n$ labelled leaves and $k$ reticulations as $n$ grows. It covers fixed $k$ and $k$ that grows slowly with $n$. The count comes from placing extra arcs on rooted binary trees.

**Definitions.** A rooted binary phylogenetic network on leaf set $[n] = \{1,\dots,n\}$ is a rooted acyclic digraph whose non-root, non-leaf vertices are tree vertices (in-degree 1, out-degree 2) or reticulation vertices (in-degree 2, out-degree 1). It is **tree-child** if every non-leaf vertex has a child that is a tree vertex or leaf, and **normal** if it is tree-child and has no shortcut (no arc $(u,v)$ with another directed path from $u$ to $v$). A network **displays** a rooted binary tree on $[n]$ if that tree is obtained by deleting, for each reticulation vertex, one of its two incoming arcs and suppressing the resulting vertices of in-degree 1 and out-degree 1. Let $N_{n,k}$ count normal networks with $n$ leaves and $k$ reticulations, and let $r_n = (2n-3)!!$ be the number of rooted binary trees on $[n]$. Here $e$ is Euler's number, $f(n) \sim g(n)$ means $f(n)/g(n) \to 1$ as $n \to \infty$, and $k = o(n^{1/3})$ means $k/n^{1/3} \to 0$.

**Tree decoration.** A $k$-fold decorated tree places, one at a time, $k$ new arcs $(p_i, p'_i)$ between subdivision points of the edges of a rooted binary tree $T$ (with a root edge). For a fixed base tree there are

$$|S(T,k)| = \frac{(2n-1)(2n)\cdots(2n+2k-2)}{k!} \sim \frac{4^k n^{2k}}{k!}$$

such decorations, so in total $|S(n,k)| = r_n\,|S(T,k)| \sim \frac{2^{2k-1}\sqrt2}{k!}\big(\tfrac{2}{e}\big)^n n^{n+2k-1}$.

**Theorem.** For fixed $k$, as $n \to \infty$, since a normal network with $k$ reticulations displays exactly $2^k$ trees,

$$N_{n,k} \sim \frac{2^{k-1}\sqrt2}{k!}\Big(\frac{2}{e}\Big)^n n^{n+2k-1},$$

and this remains valid when $k = o(n^{1/3})$.

## Expansion

Each normal network with $k$ reticulations arises from exactly $2^k$ (tree, decoration) pairs, one for each displayed tree. So counting normal networks reduces to counting the decorations that produce them. Making the $k$-dependence explicit extends the result to $k = o(n^{1/3})$.

## Sources

- M. Fuchs, M. Steel, Q. Zhang, "Asymptotic enumeration of normal and hybridization networks via tree decoration", Bulletin of Mathematical Biology (2025), Corollary 7 (Eq 5) and Section 3 (Allowing k to Grow (Slowly) with n), <https://doi.org/10.1007/s11538-025-01444-y>, PMCID PMC12058904.
