# Similarity-aware data splitting

Splitting biomolecular datasets (proteins, small molecules, sequences, drug-target pairs) into training, validation and test folds so that similar entities do not straddle folds, while respecting fold sizes and class proportions. The exact problem is NP-hard; a cluster-level integer linear program gives a constant-size surrogate.

- [NP-hardness of leakage-minimizing data splitting](np-hardness-of-leakage-minimizing-data-splitting.md)
- [ILP formulation of (k, R, C)-DataSAIL](ilp-formulation-of-k-r-c-datasail.md)
- [Cluster unpacking preserves split constraints](cluster-unpacking-preserves-split-constraints.md)
- [Datasets for leakage-minimizing data splitting](dataset.md)
- [Total cardinality of an entity type](type-total.md)
- [Total cardinality of a class within an entity type](class-total.md)
- [Cardinality of an entity type in a fold](fold-type-total.md)
- [Cardinality of a class within an entity type in a fold](fold-class-total.md)
- [Information leakage of a split](leakage.md)
- [Size constraints](satisfies-size-constraints.md)
- [Stratification constraints](satisfies-stratification-constraints.md)
- [Feasible splits](is-feasible-split.md)
- [Optimal splits](is-optimal-split.md)
- [Feasible splits of bounded leakage](has-feasible-split-within.md)
- [Datasets of the (k, R, C)-DataSAIL problem](is-valid.md)
- [Admissible split fractions and tolerances](valid-parameters.md)

## Folds and constraints

- [The folds of a split share out each entity type](sum-fold-type-total.md)
- [Data with one class have the same feasible splits for more classes](is-feasible-split-iff-of-is-valid-one.md)

## The dataset of a graph

- [The dataset of a graph](graph-dataset.md)
- [Cut size of a split of a graph](cut-size.md)
- [Balanced splits](is-balanced.md)
- [The leakage of a split of a graph's dataset is its cut size](leakage-graph-dataset.md)
- [Size constraints of a graph's dataset are balance](satisfies-size-constraints-graph-dataset.md)
- [Optimal splits of a graph's dataset are its minimum $k$-sections](is-optimal-split-graph-dataset-iff.md)

## The decision problem

- [Encoded rational numbers](encoded-rat.md)
- [Value of an encoded rational number](val.md)
- [Encoded (k, R, C)-DataSAIL instances](data-sailinstance.md)
- [The dataset of an encoded instance](to-dataset.md)
- [Split fractions of an encoded instance](fractions.md)
- [Well-formed (k, R, C)-DataSAIL instances](well-formed.md)
- [Yes-instances of the (k, R, C)-DataSAIL decision problem](feasible.md)
- [The (k, R, C)-DataSAIL problem as a decision problem](data-saildec.md)
- [The decision problem on encoded instances](data-saildec-bit-encode.md)

## A map from PARTITION

- [Cardinalities of the PARTITION gadget](partition-gadget-cards.md)
- [The (k, R, C)-DataSAIL instance of a PARTITION instance](from-partition.md)
- [Answer-preserving map from PARTITION to the (k, R, C)-DataSAIL problem](data-saildec-from-partition.md)
