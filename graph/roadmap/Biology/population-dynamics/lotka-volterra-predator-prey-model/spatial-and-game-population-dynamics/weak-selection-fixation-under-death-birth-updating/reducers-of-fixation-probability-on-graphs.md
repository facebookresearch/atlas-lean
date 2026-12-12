# Isothermal graphs as reducers of fixation under death-Birth updating

Open problem: decide whether every isothermal weighted graph other than the complete graph is a reducer of fixation for the death-Birth Moran process, that is, whether its fixation probability for a single mutant of fitness $r$ is below that of the complete graph for every $r\ne1$; Allen et al. (2020) state this question as open.

**Graphs.** Let $G$ be a connected undirected graph on $N\ge3$ vertices with edge weights $w_{ij}=w_{ji}\ge0$, no self-loops ($w_{ii}=0$) and weighted degrees $w_i=\sum_jw_{ij}$. $G$ is isothermal if all weighted degrees are equal. $K_N$ is the complete graph on the same vertices with all off-diagonal weights equal to $1$.

**Process.** Each vertex holds a resident of fitness $1$ or a mutant of fitness $r>0$. In death-Birth updating a vertex $i$ is chosen uniformly at random to die, and it is replaced by the offspring of a vertex $j$ chosen with probability proportional to $w_{ij}$ times the fitness of $j$. A single mutant is placed at a uniformly random vertex, and $\rho_G(r)$ is the probability that mutants eventually occupy every vertex. $G$ is a reducer of fixation if

$$\rho_G(r)<\rho_{K_N}(r)\qquad\text{for every }r\in(0,1)\cup(1,\infty).$$

At $r=1$ both probabilities equal $1/N$.

**Question.** Decide whether every isothermal graph $G$ on $N\ge3$ vertices whose weights are not all equal (after scaling) to those of $K_N$ is a reducer of fixation.

## What would settle it

- A proof that every such isothermal graph satisfies $\rho_G(r)<\rho_{K_N}(r)$ for all $r\ne1$; or
- an explicit isothermal graph, not a rescaling of $K_N$, and a value $r\ne1$ with $\rho_G(r)\ge\rho_{K_N}(r)$, with proof.

## Status

Status (as of 2026-12-12): Open problem as posed by Allen et al. (2020, Discussion). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

In the Discussion the source notes that the previously known reducers of fixation were isothermal, exhibits reducers that are not isothermal, and writes that the converse question, "whether all isothermal graphs are reducers", "remains open". It also states as open whether reducers of fixation exist for Birth-death updating. Under weak selection, isothermal graphs neither amplify nor suppress selection for death-Birth updating: their fixation probability agrees with that of the complete graph to first order in the selection strength, as stated in [Weak-selection isothermal theorem for death-Birth updating](weak-selection-isothermal-theorem-for-death-birth-updating.md). Tkadlec, Pavlogiannis, Chatterjee and Nowak (2020) prove that amplification under death-Birth updating is transient and bounded, with $\rho_G(r)\le1-1/(r+1)$ for every graph and every $r>1$, and Lieberman, Hauert and Nowak (2005) introduced evolutionary dynamics on graphs.

## Depends on

- [Complete Fixation](complete-fixation.md)
- [Neutral fixation probability of a single mutant under death-Birth updating](fixation-prob-one.md)

## Proof depends on

None.

## Informally uses

- [Weak-selection isothermal theorem for death-Birth updating](weak-selection-isothermal-theorem-for-death-birth-updating.md)

## Expansion

A formal statement defines finite connected weighted undirected graphs without self-loops, isothermality as equality of all weighted degrees, the death-Birth Markov chain on mutant sets with mutant fitness $r$, the fixation probability from a uniformly random initial mutant, and the complete-graph fixation probability. It states the proposition that every isothermal graph that is not a rescaling of $K_N$ satisfies $\rho_G(r)<\rho_{K_N}(r)$ for all $r\in(0,1)\cup(1,\infty)$.

## Sources

- Benjamin Allen et al., "Transient amplifiers of selection and reducers of fixation for death-Birth updating on graphs", *PLOS Computational Biology* 16 (2020), e1007529, Discussion. <https://doi.org/10.1371/journal.pcbi.1007529>
- Josef Tkadlec, Andreas Pavlogiannis, Krishnendu Chatterjee and Martin A. Nowak, "Limits on amplifiers of natural selection under death-Birth updating", *PLOS Computational Biology* 16 (2020), e1007494. <https://doi.org/10.1371/journal.pcbi.1007494>
- Erez Lieberman, Christoph Hauert and Martin A. Nowak, "Evolutionary dynamics on graphs", *Nature* 433 (2005), 312–316. <https://doi.org/10.1038/nature03204>
