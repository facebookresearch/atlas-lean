# Universal satisfiability of local ReLU GNNs is undecidable

No multi-stack machine decides the following predicate. The input describes a local aggregate-combine $n$-GNN with rational coefficients and ReLU in every layer. Both neighbor sums are allowed and all global readout matrices are zero. The number $n\ge 1$ of colors, the positive depth and the positive layer widths may vary.

The answer is yes exactly when some finite nonempty directed $n$-graph has first final feature at least $1/2$ at **every** vertex. Self-loops are allowed and the edge relation need not be symmetric.

As a coding convention, use the network description on the standard primitive recursively coded product

$$
\mathbb N\times\mathbb N\times\operatorname{List}(\mathbb N)\times\operatorname{List}(\mathbb N)\times\operatorname{List}(\mathbb Z\times\mathbb N).
$$

The fields are $n$, the layer count $L$, the dimensions from layer $0$ to $L$, $L$ activation codes (all $0$ for ReLU) and the concatenated layer data in increasing order. Each layer lists the self, outgoing, incoming and readout matrices row by row, then the bias vector, using reduced fractions with positive denominator. Reject any tuple not describing a network in the specified class.

## Depends on

- [Aggregate-combine graph neural networks](aggregate-combine-graph-neural-networks.md)
- [NGraph](ngraph.md)
- [GNN](gnn.md)
- [Semantics](semantics.md)
- [Computable Activation](computable-activation.md)
- [Std Activation](std-activation.md)
- [Eval](eval.md)
- [Relu](relu.md)
- [Description](description.md)
- [Matrix Code](matrix-code.md)
- [Rat Code](rat-code.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Local modal formulas with two-hop Presburger quantifiers](local-two-hop-presburger-formulas.md)
- [Local ReLU GNNs express local two-hop formulas](two-hop-formulas-in-local-relu-gnns.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Give the effective encoding of a two-counter machine with $m\ge 1$ instructions, starting at instruction $1$ with both counters zero, by a local two-hop formula over $m+5$ colors. Show that halting is equivalent to the formula holding at every vertex of some finite nonempty directed graph. Check both the graph built from a halting run and the extraction of a finite run starting at a start vertex. Match the zero-test with decrement on the nonzero branch to the machine halting problem, and compose the encoding with the effective formula translation on the chosen codes.

## Sources

- M. Benedikt, C.-H. Lu, B. Motik and T. Tan, [*Decidability of Graph Neural Networks via Logical Characterizations*](https://doi.org/10.4230/LIPIcs.ICALP.2024.127), ICALP 2024, LIPIcs 297, article 127, §2, Definitions 1–5 and 15 (model and acceptance problem), §4.1, Definition 42 (instructions) and Lemma 43 and Theorem 44, pp. 127:13–14 (directed case).
- M. Benedikt, C.-H. Lu and T. Tan, [*Decidability of Graph Neural Networks via Logical Characterizations*](https://arxiv.org/abs/2404.18151v4), arXiv:2404.18151v4 (2025), §6.3, Lemma 6.17 and Theorem 6.18 (encoding and directed result).
