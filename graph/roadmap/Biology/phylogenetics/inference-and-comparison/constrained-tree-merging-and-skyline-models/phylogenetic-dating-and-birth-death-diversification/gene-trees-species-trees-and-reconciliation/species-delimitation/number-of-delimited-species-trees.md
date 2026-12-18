# Number of delimited species trees

A **delimited species tree** on a nonempty set $X$ of $n \ge 1$ labelled samples is a partition of $X$ into $k \ge 1$ non-empty blocks (species), together with a rooted binary tree whose leaves are the $k$ blocks (no tree is needed when $k = 1$).

**Proposition.** For $n \ge 1$, the number of delimited species trees on $n$ samples is

$$D(n) = \sum_{k=1}^{n} \left\{ {n \atop k} \right\} (2k - 3)!!,$$

where $\left\{ {n \atop k} \right\}$ is the Stirling number of the second kind, $(2k - 3)!! = 1 \cdot 3 \cdots (2k - 3)$ is the number of rooted binary trees on $k$ labelled leaves ([Schröder's count of rooted binary phylogenetic trees](../../../../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/nat-card-rooted-binary-tree.md)), and $(-1)!! = 1$. Moreover, the number of ways to split one species of $m \ge 1$ samples into two species is $\left\{ {m \atop 2} \right\} = 2^{m-1} - 1$.

## Remarks

The source's claims beyond the statement above. O'Meara (2010), section "Computational Complexity of the Problem", equation (2): with *n* samples assigned to a number of species that is not known, equation (2) counts the rooted bifurcating species topologies that are possible (*n* ≥ 2). Section "Approach 1: KC delimitation": with no knowledge of how the 20 samples are placed or assigned, delimited species trees, $6.03 \times 10^{23}$ of them, would have needed evaluating. Section "Search Strategy": an initial species containing 25 samples admits *S*(25,2), that is 16,777,215, distinct ways of assigning its samples to the 2 species that result.

## Sources

- B. C. O'Meara, "New heuristic methods for joint species delimitation and species tree inference", Systematic Biology 59 (2010), 59–73, sections "Computational Complexity of the Problem" (equation (2)), "Approach 1: KC delimitation" and "Search Strategy", <https://doi.org/10.1093/sysbio/syp077> (PMC5841455).
