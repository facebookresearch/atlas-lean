# Asymptotic count of hybridization networks

This page asks how many hybridization networks, which are tree-child networks with a temporal ranking, there are with $n$ labelled leaves and $k$ reticulations as $n$ grows. It covers fixed $k$ and $k$ that grows slowly with $n$.

**Definitions.** A rooted binary phylogenetic network on leaf set $[n] = \{1,\dots,n\}$ is a rooted acyclic digraph whose non-root, non-leaf vertices are tree vertices (in-degree 1, out-degree 2) or reticulation vertices (in-degree 2, out-degree 1). It is **tree-child** if every non-leaf vertex has a child that is a tree vertex or leaf, and **normal** if it is tree-child and has no shortcut (no arc $(u,v)$ with another directed path from $u$ to $v$). A **hybridization network** is a tree-child network with a temporal ranking: dates with $T(u) < T(v)$ on tree arcs and $T(u) = T(v) = T(w)$ for a reticulation $v$ with parents $u, w$. Every hybridization network is normal. Let $N_{n,k}$ and $H_{n,k}$ count normal and hybridization networks with $n$ leaves and $k$ reticulations. Here $e$ is Euler's number, $f(n) \sim g(n)$ means $f(n)/g(n) \to 1$ as $n \to \infty$, and $k = o(n^{1/3})$ means $k/n^{1/3} \to 0$.

**Tree decoration.** A $k$-fold decorated tree places, one at a time, $k$ new arcs $(p_i, p'_i)$ between subdivision points of the edges of a rooted binary tree $T$ (with a root edge).

**Theorem.** Hybridization networks have the same asymptotics: $H_{n,k} \sim \frac{2^{k-1}\sqrt2}{k!}(2/e)^n n^{n+2k-1}$ for fixed $k$, and also for $k = o(n^{1/3})$.

## Expansion

For hybridization networks, a further estimate (Proposition 11) shows that normal decorations admitting no temporal ranking are of lower order. Exact small cases include $H_{n,1} = N_{n,1}$, $H_{4,1} = 54$, and $H_{4,2} = 36$ against $N_{4,2} = 48$.

## Sources

- M. Fuchs, M. Steel, Q. Zhang, "Asymptotic enumeration of normal and hybridization networks via tree decoration", Bulletin of Mathematical Biology (2025), Theorem 12 (Eq 15), <https://doi.org/10.1007/s11538-025-01444-y>, PMCID PMC12058904.
