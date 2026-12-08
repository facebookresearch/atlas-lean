# The MPSV-CR instance of a set-cover instance

For a finite universe $U$, a finite family
$F$ of indices of sets $S(V) \subseteq U$ and a number $c$ of copies, the instance has $c$ reads
$(e, 0), \dots, (e, c - 1)$ for each element $e \in U$, each with the single alignment $e$, and
one cluster for each index $V \in F$, consisting of the alignments $S(V)$. Cluster $V$ covers
the reads $(e, i)$ with $e \in S(V)$.

## Sources

- F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan, E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2.1 and Supplementary Material, Section 2 (Cases 1 and 2 of the reduction).
