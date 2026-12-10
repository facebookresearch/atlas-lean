# The MPSV-CR instance of a graph

For a simple graph $G$ on a finite vertex set, the
instance has one read and one cluster for each vertex; read $v$ has the single alignment $v$,
and cluster $u$ consists of $u$ and the neighbours of $u$ (its closed neighbourhood). Its
haploid conflict graph is $G$ itself, so cluster $u$ covers read $v$ exactly when $v = u$ or
$v$ is adjacent to $u$.

## Sources

- F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan, E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2.1 and Supplementary Material, Section 2 (proof of Theorem 4.1).
