# MPSV-CR as a decision problem

For $p$ haplotypes and rational weights $k$ and $l$, the
decision problem accepts a bitstring exactly when it decodes, under the canonical bitstring
encoding, to a pair of finite data $(A, M, E)$ and a threshold $(a, b)$ such that some set of
clusters of the instance of $(A, M, E)$ is satisfiable for $p$ haplotypes and the conflict graph
of $E$ and has cost $g(\mathrm{SC}) = k\,|\mathrm{SC}| + l \sum_{pe} \delta(\mathrm{SC}, pe)$
at most $a / b$ (which is $0$ when $b = 0$); it rejects every bitstring that decodes to no such
pair.

## Sources

- F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan, E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Sections 4.2 and 4.2.1.
