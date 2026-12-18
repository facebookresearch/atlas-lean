# The event tree of a demographic graph

Fix a demographic graph with at least one sampled leaf and exactly one root segment. Order its demographic events from younger to older, resolving ties so that an event introducing a segment into the backward sweep precedes any event removing that segment. Start with one active tree node per sampled leaf, labeled by the singleton block containing its population segment. At each event, take the distinct active nodes whose blocks contain any of the event's child segments. Form a new node whose block is the union of those blocks with the event's child segments removed and its parent segments inserted. Make the selected nodes children of the new node, and replace them in the active collection by that node. Thus a pulse takes one active node, whereas a split takes one or two according to whether its children occupy the same block. The event tree is the tree of nodes and edges created in this sweep, rooted at the sole remaining active node. The sampled leaves below a node are its descendant leaf nodes, including the node itself if it is a leaf.

## Depends on

- [Demographic graph with splits and admixture pulses](momi-demographic-graph.md)

## Proof depends on

None.

## Sources

- J. Kamm, J. Terhorst, R. Durbin and Y. S. Song, "Efficiently inferring the demographic history of many populations with allele count data", J. Amer. Statist. Assoc. 115 (2020), 1472–1487, doi:10.1080/01621459.2019.1635482; bioRxiv doi:10.1101/287268, version posted March 23, 2018, Section 3.2, Algorithm 1, and Figure 1(c).
