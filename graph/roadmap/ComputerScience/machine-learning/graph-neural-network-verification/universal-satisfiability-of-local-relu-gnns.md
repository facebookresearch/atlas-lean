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

- [Local modal formulas with two-hop Presburger quantifiers](local-two-hop-presburger-formulas.md)
- [Local ReLU GNNs express local two-hop formulas](two-hop-formulas-in-local-relu-gnns.md)
- [Mapping reductions are computed by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Supply the CM2 halting prerequisite for Dudenhefner's instruction set, not the zero jump of ICALP Definition 42. An increment advances one position. A conditional decrement advances unchanged at zero and otherwise decrements and jumps to its target. A missing instruction halts. Reduce the given initial configuration to a designated entry with both counters zero.

Give effective local two-hop clauses for the program positions and counter changes. Require a start in every nonempty model, no configuration predecessor at a start and a unique one at each other configuration. Show that a finite directed witness yields a run from the start to a halt, excluding a cycle on that path, and construct a witness from a halting run. Compose with the translation on finite network descriptions.

## Sources

- A. Dudenhefner, [*Certified Decision Procedures for Two-Counter Machines*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol228-fscd2022/LIPIcs.FSCD.2022.16/LIPIcs.FSCD.2022.16.pdf), FSCD 2022, Remark 1 (zero jumps), Definition 2, Problem 5 and Theorem 6 (CM2 with a supplied configuration), pp. 16:2–4.
- M. Benedikt, C.-H. Lu, B. Motik and T. Tan, [*Decidability of Graph Neural Networks via Logical Characterizations*](https://doi.org/10.4230/LIPIcs.ICALP.2024.127), ICALP 2024, LIPIcs 297, article 127, §2, Definitions 1–5 and 15 (model and acceptance problem), §4.1, Definition 42 and Lemma 43 (different machine model), Theorem 44 (directed statement), pp. 127:13–14.
- M. Benedikt, C.-H. Lu and T. Tan, [*Decidability of Graph Neural Networks via Logical Characterizations*](https://arxiv.org/abs/2404.18151v4), arXiv:2404.18151v4 (2025), §6.3, Definition 6.16 and Lemma 6.17 (zero-jump encoding, not CM2), Theorem 6.18 (directed statement).
