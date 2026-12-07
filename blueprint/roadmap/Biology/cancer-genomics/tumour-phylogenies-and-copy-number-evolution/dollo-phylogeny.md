# Dollo(k) phylogeny of cells and mutations

A rooted tree on the nodes `V` with:

* each cell `c` at a leaf `leaf c`, a node with no node below it (cells drawn from one
  subpopulation may share a leaf);
* each mutation `m` acquired at exactly one node `gain m`, the node labeled `m⁺`, which is not
  the root (the root is the unmutated ancestor);
* for each loss slot `l : Fin k`, either no loss (`loss m l = none`) or a node `v` labeled
  `m⁻_(l+1)` (`loss m l = some v`), so `m` is lost at no more than `k` nodes;
* every loss of `m` strictly below the gain of `m`, and two different loss slots of `m` at nodes
  of which neither is an ancestor of the other (in particular at distinct nodes): each loss
  removes `m` from a lineage that carries it, and no root-to-leaf path loses `m` twice.

With `k = 0` there are no losses and the tree is a directed perfect phylogeny.

## Sources

- S. Ciccolella et al., *gpps: an ILP-based approach for inferring cancer progression with mutation losses from single cell data*, BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods (a phylogeny is a rooted tree labeled by mutation gains and losses, with the rows mapped to its leaves), “The model of evolution” (the Dollo(k) model and the loss nodes `m⁻ᵢ`), and “Hill climbing” (loss nodes that no longer apply are contracted), https://doi.org/10.1186/s12859-020-03736-7.
