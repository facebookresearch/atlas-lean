# HGT or hybridization with extinction: any network

This page concerns branching processes that grow a rooted binary phylogenetic network using speciation, extinction, and either horizontal gene transfer (n-type) or hybrid speciation (m-type) reticulation events, and asks which networks such a generator can produce.

**Setting.** A *phylogenetic network* is a rooted directed acyclic graph whose out-degree zero nodes (*leaves*) have in-degree one. It is *binary* if every internal node is a *tree node* (in-degree one, out-degree two) or a *reticulation node* (in-degree two, out-degree one). A rooted binary phylogenetic network is grown by a branching process acting on its current leaves. In *speciation*, a leaf becomes a cherry: it gets two new leaf children. In *extinction*, a leaf is removed. Three local reticulation events act on a pair of current leaves $x,y$:

- **y-type (merging):** $x$ and $y$ are glued into one reticulation node with a single new leaf $z$ below it;
- **n-type (horizontal gene transfer or introgression):** new leaves $x'$ below $x$ and $y'$ below $y$ are added together with a horizontal arc from $x$ to $y$ (or $y$ to $x$);
- **m-type (hybrid speciation):** $x$ and $y$ both branch, and one new child of each is glued into a reticulation, giving three new leaves $x',y',z$.

**Lemma.** HGT (n-type) or hybridization (m-type), together with speciation and extinction, can generate every network.

## Expansion

This follows from [Merging and speciation generate every network](merging-and-speciation-generate-every-network.md) since a merge equals an n-type event plus one extinction, or an m-type event plus two extinctions.

## Sources

- Remie Janssen, Pengyu Liu, "Comparing the topology of phylogenetic network generators", arXiv:2106.06727 (2021), Lemma B.4 of Appendix B, <https://doi.org/10.48550/arXiv.2106.06727>.
