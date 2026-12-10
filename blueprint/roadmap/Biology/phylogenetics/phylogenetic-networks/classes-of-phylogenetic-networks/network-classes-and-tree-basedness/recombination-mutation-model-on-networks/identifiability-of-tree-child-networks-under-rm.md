# Identifiability of tree-child networks under RM

This page studies the identifiability of tree-child phylogenetic networks under the recombination–mutation model. It asks whether the distribution of alignments determines the network within a class of tree-child networks.

**Setting.** Let $N$ be a rooted binary phylogenetic network on a finite set $X$. It is a directed acyclic graph with one root of in-degree zero and leaves (out-degree zero, in-degree one) labelled by $X$. Every other vertex is either a tree vertex (in-degree one, out-degree two) or a reticulation (in-degree two, out-degree one). Deleting one of the two incoming arcs at every reticulation gives a rooted tree $T_R$, one for each choice $R$. Forgetting directions, the **embedded spanning trees** $S(N)$ are these trees up to isomorphisms fixing $X$, and $|S(N)|$ is their number. An **$X$-tree** is an unrooted tree with leaf set exactly $X$ whose internal vertices have degree $2$ or $3$. $N$ is **tree-child** if every non-leaf vertex has a child that is a tree vertex or a leaf. Two networks on $X$ are isomorphic if there is a directed graph isomorphism between them that is the identity on $X$.

*Tree model $M(\mu)$.* A character is a map from $X$ into a finite alphabet $\Sigma$. The root state is uniform on $\Sigma$. Along each arc, the state changes to each specific other letter with probability $\mu$, so it changes with probability $(|\Sigma|-1)\mu$. An alignment of length $L$ is an $L$-tuple of characters, that is, an element of $\Sigma^{XL} = (\Sigma^L)^{|X|}$. Its $L$ columns are its sites.

*Network model $RM(\mu,p)$.* Take a network with $\omega$ reticulations such that every tree of $S(N)$ is an $X$-tree and $|S(N)| = 2^\omega$. Run a Markov chain on the trees $T_R$. Start with a uniformly random parent at each reticulation. Between consecutive sites, switch the parent of each reticulation independently with probability $p$ (recombination). Each site evolves under $M(\mu)$ on the current tree. The stationary probability of each tree is $2^{-\omega}$. Write $D(\Sigma^{XL} \mid N, RM(\mu,p))$ for the induced distribution on alignments. It is the map that sends each $A \in \Sigma^{XL}$ to its probability $\Pr\{A \mid N, RM(\mu,p)\}$.

*Identifiability.* Two networks $N, N'$ on $X$ are **distinguished** under $RM(\mu,p)$ if $D(\Sigma^{XL} \mid N, RM(\mu,p)) \neq D(\Sigma^{XL} \mid N', RM(\mu,p))$ for some $L$. A class of networks is **identifiable** under $RM(\mu,p)$ if all pairs of non-isomorphic networks in the class are distinguished from each other under $RM(\mu,p)$.

**Theorem.** Let $\mu \in (0, 1/|\Sigma|)$. The class of tree-child networks on $X$ with a fixed number of reticulations and no arc from the root to a reticulation is identifiable under $RM(\mu,p)$.

## Expansion

Once equal distributions recover $S(N)$, the tree-child uniqueness theorem then recovers $N$.

## Sources

- Andrew Francis and Vincent Moulton, "Identifiability of tree-child phylogenetic networks under a probabilistic recombination-mutation model of evolution", arXiv:1712.04223 (2017), Corollary 6.3, <https://doi.org/10.48550/arXiv.1712.04223>. Published version: Journal of Theoretical Biology, Volume 446, 7 June 2018, Pages 160-167, <https://doi.org/10.1016/j.jtbi.2018.03.011>.
