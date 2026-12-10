# HGT and speciation give only orchard networks

This page concerns branching processes that grow a rooted binary phylogenetic network using only speciation and horizontal gene transfer (n-type) reticulation events at the leaves, and asks which class of networks such a generator can produce.

**Setting.** A *phylogenetic network* is a rooted directed acyclic graph whose out-degree zero nodes (*leaves*) have in-degree one. It is *binary* if every internal node is a *tree node* (in-degree one, out-degree two) or a *reticulation node* (in-degree two, out-degree one). A rooted binary phylogenetic network is grown by a branching process acting on its current leaves. In *speciation*, a leaf becomes a cherry: it gets two new leaf children. A local reticulation event acts on a pair of current leaves $x,y$:

- **n-type (horizontal gene transfer or introgression):** new leaves $x'$ below $x$ and $y'$ below $y$ are added together with a horizontal arc from $x$ to $y$ (or $y$ to $x$).

A network is *orchard* if it can be reduced to a single vertex by a sequence of cherry and reticulated-cherry reductions.

**Lemma.** HGT (n-type) together with speciation generates only orchard networks.

## Expansion

This holds because speciation and n-type additions are exactly the inverse steps of cherry picking, so reversing the generation history is a cherry-picking sequence.

## Sources

- Remie Janssen, Pengyu Liu, "Comparing the topology of phylogenetic network generators", arXiv:2106.06727 (2021), Lemma B.2 of Appendix B, <https://doi.org/10.48550/arXiv.2106.06727>.
