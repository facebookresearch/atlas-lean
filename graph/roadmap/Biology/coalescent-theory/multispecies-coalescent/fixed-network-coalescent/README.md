# Network multispecies coalescent on a fixed network

At one locus, trace a finite nonempty sample of labelled gene copies backwards through a fixed,
time-consistent rooted network. Lineages coalesce in each population according to Kingman’s
coalescent for the nonnegative length of its branch. At each reticulation every surviving lineage
chooses independently between the two parent edges with probabilities $\gamma$ and $1-\gamma$,
where $0\leq\gamma\leq1$ can differ between reticulations. The root population continues until
there is one lineage.

## Idea

The unit that chooses a parent is a lineage, not a taxon or an entire locus. Two lineages reaching
the same reticulation can take different edges. With zero-one inheritance there is just one
possible route for each. The displayed tree then needs branch lengths as well as a topology:
the lengths specify how long lineages spend together in each population.

## Statements

- [Lineage process under independent inheritance](lineage-process.md)
- [Gene-tree topology weights under independent inheritance](network-gene-tree-weight.md)
- [Normalization of the network gene-tree topology weights](network-gene-tree-normalization.md)
- [Measurability of the gene-tree law in the network parameters](network-parameter-kernel.md)
- [Two lineages at one reticulation](two-lineages-at-one-reticulation.md)
- [Displayed topology selected by zero-one inheritance](zero-one-displayed-topology.md)
- [Zero-one inheritance gives the displayed species-tree law](zero-one-displayed-tree-law.md)
