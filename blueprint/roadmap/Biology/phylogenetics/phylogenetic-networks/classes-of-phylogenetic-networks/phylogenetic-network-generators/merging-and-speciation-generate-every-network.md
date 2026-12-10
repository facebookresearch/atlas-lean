# Merging and speciation generate every network

This page concerns branching processes that grow a rooted binary phylogenetic network from its current leaves using only speciation and merging (y-type) reticulation events, and asks which network topologies such a generator can produce.

**Setting.** A *phylogenetic network* is a rooted directed acyclic graph whose out-degree zero nodes (*leaves*) have in-degree one. It is *binary* if every internal node is a *tree node* (in-degree one, out-degree two) or a *reticulation node* (in-degree two, out-degree one). A rooted binary phylogenetic network is grown by a branching process acting on its current leaves. In *speciation*, a leaf becomes a cherry: it gets two new leaf children. A local reticulation event acts on a pair of current leaves $x,y$:

- **y-type (merging):** $x$ and $y$ are glued into one reticulation node with a single new leaf $z$ below it.

**Lemma.** Merging (y-type) together with speciation can generate every network topology.

## Expansion

Induct on the number of reticulations: if some leaf hangs directly below a reticulation, delete it and split the reticulation into two leaves to get a network with one fewer reticulation from which one merge restores the original; otherwise first prune a pendant subtree below a reticulation (speciation regrows it).

## Sources

- Remie Janssen, Pengyu Liu, "Comparing the topology of phylogenetic network generators", arXiv:2106.06727 (2021), Lemma B.1 of Appendix B, <https://doi.org/10.48550/arXiv.2106.06727>.
