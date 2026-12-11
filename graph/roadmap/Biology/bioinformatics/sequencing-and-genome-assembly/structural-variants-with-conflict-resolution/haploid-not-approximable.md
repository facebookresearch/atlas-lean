# Haploid MPSV-CR is hard to approximate within $n^{1 - \varepsilon}$

**Haploid MPSV-CR is hard to approximate within $n^{1 - \varepsilon}$** (Theorem 4.1).
Suppose $\mathrm{P} \ne \mathrm{NP}$ and let $\varepsilon > 0$. Then there is no
polynomial-time computable map $A$ from finite data $x$ of MPSV-CR instances to lists of
natural numbers such that, for every $x$ with $n \ge 1$ clusters, the set of clusters named by
$A(x)$ is satisfiable for a haploid genome with the conflict graph of $x$ and its cost
$g = |\mathrm{SC}| + \sum_{pe} \delta(\mathrm{SC}, pe)$ (weights $k = l = 1$) is at most
$n^{1 - \varepsilon}$ times the cost of every satisfiable set of clusters.

## Sources

- F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan, E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2.1 and Theorem 4.1; the proof, an approximation-preserving reduction from minimum independent dominating set, is in Supplementary Material, Section 2.
