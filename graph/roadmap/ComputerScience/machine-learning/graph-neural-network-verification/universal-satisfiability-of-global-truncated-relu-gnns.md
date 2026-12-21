# Universal satisfiability of global truncated-ReLU GNNs is undecidable

No multi-stack machine decides whether a given $n$-GNN in the class $\mathrm{BGTrReLU}$ accepts every vertex of some finite nonempty directed $n$-graph. Loops are allowed and symmetry is not required.

The $n$ colors are arbitrary vertex subsets. Each vertex starts with its vector of color indicators. A layer adds four rational matrix products and a rational bias, then applies $q\mapsto\min(1,\max(0,q))$ entrywise. The four inputs are the previous features of the vertex itself, the sums over its out- and in-neighbors separately, and the sum over all vertices (global readout). Empty sums are zero. No matrix is required to be nonzero. The vertex is accepted if its first final feature is at least $1/2$.

Use the following coding convention for the network description, with the standard primitive recursive product and list encodings:

$$
\mathbb N\times\mathbb N\times\operatorname{List}(\mathbb N)\times\operatorname{List}(\mathbb N)\times\operatorname{List}(\mathbb Z\times\mathbb N).
$$

The fields are the color count $n$, depth $L$, widths $d_0=n,\ldots,d_L$, $L$ activation codes (all $1$ for truncated ReLU), and the concatenated layer data. Depth and all widths are positive and may vary. For $\ell=1,\ldots,L$ list the $d_\ell\times d_{\ell-1}$ self, outgoing, incoming and global matrices in that order, row by row, then the bias of length $d_\ell$. Encode each rational by its reduced numerator and positive denominator. Reject malformed inputs. The graph is not part of the input.

## Remarks

The source's claims beyond the statement above. For local networks with eventually constant activations, universal satisfiability is decidable (Benedikt, Lu, Motik and Tan, ICALP 2024, Theorem 28).

## Depends on

- [Aggregate-combine graph neural networks](aggregate-combine-graph-neural-networks.md)
- [NGraph](ngraph.md)
- [GNN](gnn.md)
- [Semantics](semantics.md)
- [Computable Activation](computable-activation.md)
- [Std Activation](std-activation.md)
- [Eval](eval.md)
- [Truncated Re LU](truncated-re-lu.md)
- [Description](description.md)
- [Matrix Code](matrix-code.md)
- [Rat Code](rat-code.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The simpler Hilbert's tenth problem SHTP](../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/two-variable-logic-and-its-extensions/percentage-quantifiers/simpler-hilbert-s-tenth-problem.md)
- [The simpler Hilbert's tenth problem SHTP is undecidable](../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/two-variable-logic-and-its-extensions/percentage-quantifiers/simpler-hilbert-s-tenth-problem-is-undecidable.md)
- [Modal formulas with local and global Presburger counts](modal-presburger-counts.md)
- [Truncated-ReLU GNNs express modal formulas with global Presburger counts](modal-presburger-formulas-in-truncated-relu-gnns.md)
- [Mapping reductions are computed by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Verify that the simple equation system reduction gives a formula true at **every** vertex of some finite nonempty directed graph exactly when the system has a solution over $\mathbb N$. Ordinary finite satisfiability alone is not this assertion. Check the global tests for all equation slices, including the all-zero and empty-system cases, and the extraction of a solution from a witness.

Use the SHTP predicate on $\mathbb N$ that holds exactly for codes of solvable systems. With the computable coding and validity test of SHTP, construct a total map to the description tuples above. Send invalid codes to the rejected tuple $(0,0,[],[],[])$. For valid codes, translate the formula vertexwise, using truth over one color for the empty system. Verify that the output is universally satisfiable exactly on yes inputs. Show that a multi-stack machine computes the map on binary codes and use the machine characterization of many-one reductions before transferring decidability.

## Sources

- M. Benedikt, C.-H. Lu, B. Motik and T. Tan, [*Decidability of Graph Neural Networks via Logical Characterizations*](https://doi.org/10.4230/LIPIcs.ICALP.2024.127), ICALP 2024, LIPIcs 297, article 127, §2, Definitions 1–5 and 15 (model and decision problem); §3.2, Lemma 31 and Theorem 33, pp. 127:10–11 (a similar reduction is indicated, not detailed); §3.1, Theorems 26 and 28 (translation and local contrast).
- M. Benedikt, C.-H. Lu and T. Tan, [*Decidability of Graph Neural Networks via Logical Characterizations*](https://arxiv.org/abs/2404.18151v4), arXiv:2404.18151v4 (2025), an unrefereed preprint of the journal version, cited for proof details only and settling nothing on this page: §3.1, Table II and §4.2, Lemma 4.18 and Theorem 4.20 (the all-vertices condition in the reduction).
- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, [*On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics*](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36), FSTTCS 2021, LIPIcs 213, article 36, §3.1, Definition 2 and the preceding paragraph, p. 36:6 (source problem with pairwise distinct variables in each sum or product).
