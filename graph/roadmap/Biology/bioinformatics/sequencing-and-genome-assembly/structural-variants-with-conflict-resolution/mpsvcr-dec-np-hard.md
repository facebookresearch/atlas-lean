# NP-hardness of MPSV-CR for all positive weights

For a haploid ($p = 1$) or diploid
($p = 2$) genome and positive rational weights $k$ and $l$, the MPSV-CR problem takes discordant
paired-end reads with candidate alignments, candidate SV clusters of alignments and a conflict
graph on the clusters, and asks for a set $\mathrm{SC}$ of clusters with no $p + 1$ pairwise
conflicting clusters minimizing
$g(\mathrm{SC}) = k\,|\mathrm{SC}| + l \sum_{pe} \delta(\mathrm{SC}, pe)$, where
$\delta(\mathrm{SC}, pe) = 1$ when no cluster of $\mathrm{SC}$ contains an alignment of $pe$
and $0$ otherwise. Its threshold decision version over the canonical bitstring encoding
(`mpsvcrDec p k l`: is there such a set with $g(\mathrm{SC}) \le a / b$ for a given threshold
$(a, b)$?) is NP-hard: every decision problem in NP has a polynomial-time many-one reduction to
it.

## Sources

- F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan, E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2.1; the proof, a reduction from minimum set cover, is in Supplementary Material, Section 2.
