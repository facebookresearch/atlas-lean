# Robinson–Foulds distance via the LCA mapping

Let $T$ be a fully binary rooted tree (every node has zero or two children) and $S$ a rooted tree with no unary node (no node, the root included, has exactly one child), with $\mathcal L(S) \subseteq \mathcal L(T)$. Write $I(\cdot)$ for the non-root internal nodes, $\mathcal C(u) = \mathcal L(S_u)$ for the cluster of node $u$, and $\mathcal H(\cdot)$ for the set of clusters of non-root internal nodes. The (unnormalized) **Robinson–Foulds distance** is

$$\mathrm{RF}(S, T) = \big|\mathcal H(S)\,\triangle\,\mathcal H(T[\mathcal L(S)])\big|,$$

with $T[\mathcal L(S)]$ the leaf-induced subtree.

The **LCA mapping** $\mathcal M_{S,T} : V(S) \to V(T)$ sends $u$ to $\mathrm{lca}_T(\mathcal C(u))$. Let $f_T(u) = 1$ if the cluster $\mathcal C(u)$ of $u \in I(S)$ is the cluster of some node of $I(T)$ (that is, lies in $\mathcal H(T)$) and $0$ otherwise, and $\mathcal F_T = \{u \in I(S) : f_T(u) = 0\}$. For the two lemmas, $S$ and $T$ have the same leaf set, $\mathcal L(S) = \mathcal L(T)$.

**Lemma 1.** $\mathrm{RF}(S, T) = |I(T)| - |I(S)| + 2\,|\mathcal F_T|$.

**Lemma 2.** For $u \in I(S)$, $f_T(u) = 1$ if and only if $|\mathcal C(u)| = |\mathcal L(T_{\mathcal M_{S,T}(u)})|$.

## Sources

- M. S. Bansal, J. G. Burleigh, O. Eulenstein, D. Fernández-Baca, "Robinson-Foulds supertrees", Algorithms for Molecular Biology 5 (2010) 18, Definitions 1 and 6, Lemmas 1–2, <https://doi.org/10.1186/1748-7188-5-18>, PMCID PMC2846952. The source's input trees may have unary nodes; the hypothesis that $S$ has none is added here, as both lemmas fail without it.
