# Size of a tanglegram isomorphism class

This page asks how many leaf bijections between two fixed trees with the same number of leaves give an ordered tanglegram isomorphic to a given one. The count is expressed through the leaf automorphism groups of the two trees.

Let $T$ and $S$ be (rooted or unrooted) trees with $n$ leaves each, with leaf sets $L(T)$ and $L(S)$. An **ordered tanglegram** on $(T,S)$ is a triple $(T,\phi,S)$ with $\phi: L(T) \to L(S)$ a bijection. Let $\mathrm{Aut}_L(T)$ denote the group of leaf permutations induced by automorphisms of $T$. Two tanglegrams $(T,\phi,S)$ and $(T,\phi',S)$ are **isomorphic** if there are $g \in \mathrm{Aut}_L(T)$ and $h \in \mathrm{Aut}_L(S)$ with $h \circ \phi = \phi' \circ g$.

Identify $L(T)$ and $L(S)$ with $[n] = \{1,\dots,n\}$. Then $\phi$ becomes a permutation $w$ in the symmetric group $\mathfrak{S}_n$ of $[n]$, and $\mathrm{Aut}_L(T), \mathrm{Aut}_L(S)$ become subgroups of $\mathfrak{S}_n$. For a finite group $G$, $|G|$ is its number of elements. For a subgroup $J$ of $G$, the index $[G:J]$ is the number of cosets of $J$ in $G$. Write $w^{-1}\mathrm{Aut}_L(S)\,w = \{w^{-1} h w : h \in \mathrm{Aut}_L(S)\}$ and $w\,\mathrm{Aut}_L(T)\,w^{-1} = \{w g w^{-1} : g \in \mathrm{Aut}_L(T)\}$.

**Proposition.** The number of bijections giving an ordered tanglegram isomorphic to $(T,w,S)$ is

$$
|\mathrm{Aut}_L(S)|\,\bigl[\mathrm{Aut}_L(T) : \mathrm{Aut}_L(T) \cap w^{-1}\mathrm{Aut}_L(S)\,w\bigr] = |\mathrm{Aut}_L(T)|\,\bigl[\mathrm{Aut}_L(S) : \mathrm{Aut}_L(S) \cap w\,\mathrm{Aut}_L(T)\,w^{-1}\bigr].
$$

## Expansion

Let $H = \mathrm{Aut}_L(S)$ and $K = \mathrm{Aut}_L(T)$. By the orbit-stabilizer theorem, the double coset $H w K = \{hwk : h \in H,\ k \in K\}$ has size $|H|\,[K : K \cap w^{-1} H w]$.

## Sources

- Frederick A. Matsen, Sara C. Billey, Arnold Kas, Matjaž Konvalinka, Tanglegrams: a reduction tool for mathematical phylogenetics, arXiv:1507.04784 (2015). <https://doi.org/10.48550/arXiv.1507.04784>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 15(1) (2018), 343–349, <https://doi.org/10.1109/tcbb.2016.2613040>; Proposition 15 of the arXiv version.
