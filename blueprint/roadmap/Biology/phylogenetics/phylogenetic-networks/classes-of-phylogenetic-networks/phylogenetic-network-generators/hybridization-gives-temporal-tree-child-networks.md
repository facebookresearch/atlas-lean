# Hybridization gives temporal tree-child networks

This page concerns branching processes that grow a rooted binary phylogenetic network using only speciation and hybrid speciation (m-type) reticulation events at the leaves, and asks which networks such a generator can and cannot produce.

**Setting.** A *phylogenetic network* is a rooted directed acyclic graph whose out-degree zero nodes (*leaves*) have in-degree one. It is *binary* if every internal node is a *tree node* (in-degree one, out-degree two) or a *reticulation node* (in-degree two, out-degree one). A rooted binary phylogenetic network is grown by a branching process acting on its current leaves. In *speciation*, a leaf becomes a cherry: it gets two new leaf children. A local reticulation event acts on a pair of current leaves $x,y$:

- **m-type (hybrid speciation):** $x$ and $y$ both branch, and one new child of each is glued into a reticulation, giving three new leaves $x',y',z$.

A network is *tree-child* if every non-leaf node has a child that is not a reticulation; *temporal* if its nodes admit time labels that strictly increase along tree arcs and are equal across reticulation arcs.

**Lemma.** Hybridization (m-type) together with speciation generates only temporal tree-child networks, and every binary temporal tree-child network arises this way.

## Expansion

Labelling each internal node by the step that created it is a temporal labelling, and an m-type event never creates adjacent reticulations or a tree node with two reticulation children; conversely a temporal labelling of a tree-child network can be refined so that each time slice is one speciation or one m-type event.

## Sources

- Remie Janssen, Pengyu Liu, "Comparing the topology of phylogenetic network generators", arXiv:2106.06727 (2021), Lemma B.3 of Appendix B, <https://doi.org/10.48550/arXiv.2106.06727>.
