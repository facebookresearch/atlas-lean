# MPSV-CR encodes set cover for all positive weights

Let $k, l > 0$, let $p \ge 1$, let
$U$ be a finite universe, $F$ a finite family of indices of sets $S(V)$, and $t$ a natural
number. Then some $C \subseteq F$ with $|C| \le t$ covers $U$ if and only if every element of
$U$ lies in some $S(V)$ with $V \in F$ and the conflict-free MPSV-CR instance with
$\lceil k / l \rceil$ reads per element (`setCoverInstance`) has a satisfiable set of clusters
of cost at most $k t$.

An uncovered element leaves $\lceil k / l \rceil$ reads unassigned, at a cost of at least $k$,
so it can be traded for one more set of the cover.

## Sources

- F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan, E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2.1 and Supplementary Material, Section 2 (Cases 1 and 2 of the reduction).
