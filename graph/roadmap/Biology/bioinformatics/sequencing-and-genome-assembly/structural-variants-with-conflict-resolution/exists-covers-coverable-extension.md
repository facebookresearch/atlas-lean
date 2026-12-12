# Completing a set of clusters to cover every coverable read

For every set
$\mathrm{SC} \subseteq \mathrm{MC}$ of clusters there is a set $\mathrm{SC}'$ with
$\mathrm{SC} \subseteq \mathrm{SC}' \subseteq \mathrm{MC}$ that covers every coverable read and
satisfies $|\mathrm{SC}'| + u \le |\mathrm{SC}| + \sum_{pe \in R} \delta(\mathrm{SC}, pe)$,
where $u$ is the number of uncoverable reads.

One cluster is added for each coverable read that $\mathrm{SC}$ leaves unassigned.

## Sources

- F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan, E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2.1 and Supplementary Material, Section 2.
