# Ranges of optimal transcript abundance under nonidentifiability

When RNA-seq quantification has many equally likely abundance estimates, each transcript or splicing pattern has a range of optimal expression. It is computed by linear programming in the reference-transcript model and by maximum flow over all decompositions of the splice-graph flow.

- [Raw Fiber](raw-fiber.md)
- [Linear-programming range of co-optimal transcript abundances](linear-programming-range-of-co-optimal-transcript-abundances.md)
- [Arc Record](arc-record.md)
- [Flow Query](flow-query.md)
- [Query Value](query-value.md)
- [Flow Program](flow-program.md)
- [Execute](execute.md)
- [Copy Vertices](copy-vertices.md)
- [Split Arcs](split-arcs.md)
- [Or Quant Program](or-quant-program.md)
- [Max-flow bounds on good flow over all decompositions (OR-Quant)](or-quant-eq-max-flow-interval.md)
- [Block-graph reduction of AND-quantification to OR-quantification](block-graph-reduction-of-and-quantification-to-or-quantification.md)
- [Linear-time construction of the block graph](linear-time-construction-of-the-block-graph.md)
- [Joint isoform quantification across RNA-seq samples](joint-isoform-quantification-across-rna-seq-samples/README.md)

## Sources

- H. Zheng, C. Ma, C. Kingsford, "Deriving ranges of optimal estimated transcript expression due to nonidentifiability", *Journal of Computational Biology* 29(2):121–139 (2022), Section 2.4.1, Definitions 2–6, Lemma 2, Theorem 3 (Diff-Flow), Theorem 4 (Split-Flow), Theorem 1, <https://doi.org/10.1089/cmb.2021.0444>, PMCID PMC8892959.
