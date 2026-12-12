# Set-cover approximations solve conflict-free MPSV-CR approximately

Let the conflict
hypergraph have no hyperedges, let $0 < k \le l$ and $\rho \ge 1$, and let
$\mathrm{SC} \subseteq \mathrm{MC}$ cover every coverable read with
$|\mathrm{SC}| \le \rho\,|C|$ for every $C \subseteq \mathrm{MC}$ covering every coverable read.
Then $\mathrm{SC}$ is satisfiable and $g(\mathrm{SC}) \le \rho\, g(\mathrm{SC}')$ for every
satisfiable $\mathrm{SC}'$.

The hypothesis on $r$ is the guarantee of a set-cover approximation run on the sets of coverable
reads that the clusters cover; CSLibExt's `Cslib.Algorithms.Lean.TimeM.greedySetCover_approx_log`
gives it for the greedy algorithm with $r = \ln m' + 1$, where $m'$ is the number of coverable
reads.

## Sources

- F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan, E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4 and Section 4.3 (the greedy set-cover phase).
