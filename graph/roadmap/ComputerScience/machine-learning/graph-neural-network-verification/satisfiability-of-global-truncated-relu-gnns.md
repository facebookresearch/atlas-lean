# Satisfiability of global truncated-ReLU GNNs is undecidable

No multi-stack machine decides whether a given $n$-GNN in the class $\mathrm{BGTrReLU}$ accepts at least one vertex of some finite nonempty directed $n$-graph. Loops are allowed and symmetry is not required.

The $n$ colors are arbitrary vertex subsets. Each vertex starts with its vector of color indicators. A layer adds four rational matrix products and a rational bias, then applies $q\mapsto\min(1,\max(0,q))$ entrywise. The four inputs are the previous features of the vertex itself, the sums over its out- and in-neighbors separately, and the sum over all vertices (global readout). Empty sums are zero. No matrix is required to be nonzero. The vertex is accepted if its first final feature is at least $1/2$.

Use the following coding convention for the network description, with the standard primitive recursive product and list encodings:

$$
\mathbb N\times\mathbb N\times\operatorname{List}(\mathbb N)\times\operatorname{List}(\mathbb N)\times\operatorname{List}(\mathbb Z\times\mathbb N).
$$

The fields are the color count $n$, depth $L$, widths $d_0=n,\ldots,d_L$, $L$ activation codes (all $1$ for truncated ReLU), and the concatenated layer data. Depth and all widths are positive and may vary. For $\ell=1,\ldots,L$ list the $d_\ell\times d_{\ell-1}$ self, outgoing, incoming and global matrices in that order, row by row, then the bias of length $d_\ell$. Encode each rational by its reduced numerator and positive denominator. Reject malformed inputs. The graph is not part of the input.

## Remarks

The source's claims beyond the statement above. With all global matrices zero, satisfiability is decidable for eventually constant activations and PSPACE-complete for truncated ReLU (Benedikt, Lu, Motik and Tan, ICALP 2024, Theorems 24 and 25). The paper leaves open whether the global undecidability result extends to outgoing-only aggregation (§5, p. 127:19).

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

- [Finite satisfiability with global Presburger counts is undecidable](finite-satisfiability-of-modal-presburger-counts.md)
- [Modal formulas with local and global Presburger counts](modal-presburger-counts.md)
- [Truncated-ReLU GNNs express modal formulas with global Presburger counts](modal-presburger-formulas-in-truncated-relu-gnns.md)
- [Mapping reductions are computed by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Construct a total map from integer lists to the description tuples above. Send every malformed list to the rejected tuple $(0,0,[],[],[])$. Translate each valid $\mathrm{MP}^2$ formula, adding one unused color if $n=0$. Verify for every list that the finite satisfiability predicate holds exactly when the network satisfiability predicate holds on the output, both over directed graphs. Show that a multi-stack machine computes the output code on binary inputs, returning the code of the same rejected tuple if list decoding fails. Use the machine characterization of many-one reductions before transferring decidability.

## Sources

- M. Benedikt, C.-H. Lu, B. Motik and T. Tan, [*Decidability of Graph Neural Networks via Logical Characterizations*](https://doi.org/10.4230/LIPIcs.ICALP.2024.127), ICALP 2024, LIPIcs 297, article 127, §2, Definitions 1–5 and 14 (model and decision problem); §3.2, Theorems 29 and 32 and Lemma 31, pp. 127:10–11 (reduction from Hilbert's tenth problem via finite satisfiability of $\mathrm{MP}^2$); §3.1, Theorems 24–26 (local contrast and translation).
- M. Benedikt, C.-H. Lu and T. Tan, [*Decidability of Graph Neural Networks via Logical Characterizations*](https://arxiv.org/abs/2404.18151v4), arXiv:2404.18151v4 (2025), an unrefereed preprint of the journal version, cited for proof details only and settling nothing on this page: §3.1, Table I and §4.2, Lemma 4.18 and Theorem 4.19 (directed case).
- Related journal edition: M. Benedikt, C.-H. Lu and T. Tan, [*Decidability of Graph Neural Networks via Logical Characterizations*](https://doi.org/10.1145/3800944), ACM Transactions on Computational Logic 27(2), 2026 (not read; unverified).
