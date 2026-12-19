# Minimal experiments for identifiable compartmental models

This node records a research direction: for a linear compartmental model with a given graph, which placements of inputs and outputs are minimal among those that make the parameters identifiable?

## What would settle it

Fix a family of graphs and the notion of identifiability (generic local or generic global). Then give a structural characterization of the minimal input and output configurations yielding it, together with an efficient method that finds them. Enumerating designs and running an existing identifiability test does not by itself answer the structural question.

## Status

Question 5.4 below explicitly poses the generic-local version. The generic-global variant and the request for an efficient design method are extensions considered here, not part of that question's wording. This page does not certify their present status or novelty.

Meshkat and Shiu survey structural identifiability of compartmental models and pose, as Question 5.4, which minimal configurations of inputs and outputs make a model with a given graph generically locally identifiable.

## Depends on

- [Output reachability and unidentifiable rates](identifiability-of-linear-compartmental-models/output-reachability-and-unidentifiable-rates.md)
- [Leak-count obstruction for strongly connected single-input models](identifiability-of-linear-compartmental-models/leak-count-obstruction-for-strongly-connected-single-input-models.md)
- [Identifiability of directed paths with endpoint inputs, outputs, and leaks](identifiability-of-linear-compartmental-models/identifiability-of-directed-paths-with-endpoint-inputs-outputs-and-leaks.md)

## Expansion

Output reachability rules out placements that leave a compartment with an unknown outgoing or leak rate unable to reach any output. For a strongly connected graph with one input and a fixed number of outputs, the leak-count bound uses a smaller threshold when the input compartment is also measured. A directed path with leaks exactly at its endpoints gives a sufficient placement: apply the input at the first compartment and measure the last. These results use noiseless input and output data without assuming the initial state is separately known. The [bidirected-tree and directed-cycle criteria](identifiability-of-linear-compartmental-models/identifiable-bidirected-tree-and-directed-cycle-compartmental-models.md) give further family-specific results. What remains is to characterize minimal placements and find them efficiently for a specified graph family and leak convention, treating generic local and generic global identifiability separately.

## Sources

- N. Meshkat and A. Shiu, "Structural identifiability of compartmental models: recent progress and future directions", preprint (2025), Question 5.4. <https://arxiv.org/abs/2507.04496>
