# Absence of infinite critical clusters on quasi-transitive bond graphs, as a statement

Take an infinite vertex set and labelled unoriented bonds (loops and parallel bonds are allowed). Assume the underlying connectivity graph is connected, only finitely many bonds touch each vertex, and the group of vertex and bond relabellings preserving incidence has finitely many vertex orbits. Retain each labelled bond independently with probability $p\in[0,1]$. Reachability by a finite open path, including paths of length zero, gives the clusters, and loops can be discarded for connectivity. Define $p_c$ as the infimum of the parameters at which the probability that some infinite cluster exists is positive. This is the statement that, if $p_c<1$, that probability is zero under the law at $p_c$.

Duminil-Copin (2019) writes that the case of $\mathbb Z^d$, $d\ge3$ (his Conjecture 1, $\theta(p_c)=0$), "is widely considered as the major open question in the field" (Proc. ICM 2018, Section 1.2). Hutchcroft (2016) proved that critical percolation on any quasi-transitive graph of exponential volume growth has no infinite clusters (C. R. Math. Acad. Sci. Paris 354 (2016), abstract). As of 9 December 2026, a proof of the statement here has been claimed in an OpenAI preprint, "No percolation at criticality on quasi-transitive graphs" (OpenAI Math Release preprint OAI:No-percolation-at-criticality-on-quasi-transitive-graphs-September-24-2026, September 24, 2026, Theorem 1.1). The source is a preprint; no published version is listed.

**Conventions.** Use the labelled independent bond law, incidence-preserving quasi-transitivity and the existence-event definition of $p_c$. The simple-graph [critical-probability model](../percolation-probability-and-critical-point/README.md) uses distinct unordered edges; any reduction to it must account for the parallel-bond probabilities.

## Depends on

- [Independent bonds with separate edge labels](labelled-independent-bond-law.md)

## Expansion

Develop the labelled-bond product law and measurable component events, then decompose the finite-scale exclusion proof into its crossing, separation and sprinkling ingredients. Do not replace incidence-preserving automorphisms by arbitrary underlying simple-graph automorphisms.

## Sources

- [Comparator statement: `OAI.CriticalPercolation.BondGraph.no_percolation_at_criticality`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CriticalPercolation.lean#L50-L58), in the formal development in the openai/math repository at commit 3344da59, with its [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CriticalPercolation.json).
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/213.md)
- H. Duminil-Copin, "Sixty years of percolation", *Proceedings of the International Congress of Mathematicians (ICM 2018)* (2019), 2829–2856, <https://doi.org/10.1142/9789813272880_0162>: Sections 1.2 and 1.3.1, Conjectures 1 and 2; read in [arXiv:1712.04651v1](https://arxiv.org/abs/1712.04651v1).
- T. Hutchcroft, "Critical percolation on any quasi-transitive graph of exponential growth has no infinite clusters", *Comptes Rendus Mathématique* 354 (2016), 944–947, <https://doi.org/10.1016/j.crma.2016.07.013>: abstract; read in [arXiv:1605.05301](https://arxiv.org/abs/1605.05301).
- I. Benjamini and O. Schramm, "Percolation beyond $\mathbb Z^d$, many questions and a few answers", *Electronic Communications in Probability* 1 (1996), 71–82, <https://doi.org/10.1214/ECP.v1-978> (background).
- OpenAI, "No percolation at criticality on quasi-transitive graphs", OpenAI Math Release preprint OAI:No-percolation-at-criticality-on-quasi-transitive-graphs-September-24-2026, September 24, 2026, Theorem 1.1, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/No-percolation-at-criticality-on-quasi-transitive-graphs-September-24-2026/paper.pdf>. The source is a preprint; no published version is listed.
