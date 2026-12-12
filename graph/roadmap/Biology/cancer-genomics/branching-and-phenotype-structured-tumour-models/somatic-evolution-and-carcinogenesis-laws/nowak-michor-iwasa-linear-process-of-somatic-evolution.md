# Nowak-Michor-Iwasa theorem on the linear process of somatic evolution and cancer-protective tissue architecture

In a linear array of cells where each division pushes cells outward and the last cell is lost, every cell eventually descends from the cell at the first position; a single mutant fixes exactly when it sits there, so a uniformly placed mutant fixes with probability $1/N$ whatever its fitness.

Let $N \ge 2$ cells occupy positions $1, \dots, N$. At each time step one position $i$ is chosen to divide, with probability proportional to the fitness of its cell (wild type $1$, mutant $r > 0$), independently of the past given the current configuration. The cell at $i$ stays, its daughter (of the same type) is placed at $i + 1$, the cells at $i + 1, \dots, N - 1$ move one position right and the cell at $N$ is removed (if $i = N$ the daughter is removed). There is no premature cell death and no further mutation. A mutant fixes if eventually all cells are mutants.

**Theorem (Nowak–Michor–Iwasa 2003).** Under the hypotheses above, almost surely there is a finite time after which every cell descends from the cell that occupied position $1$ at time $0$. Hence a single mutant placed at position $j$ fixes with probability $1$ if $j = 1$ and $0$ if $j \ge 2$, and if its initial position is uniform on $\{1, \dots, N\}$,

$$
\mathbb{P}(\text{fixation}) = \frac{1}{N} \qquad \text{for every } r > 0 .
$$

Proof: descendants of the position-$1$ cell always fill a prefix $\{1, \dots, k\}$, and every division of the position-$1$ cell increases $k$ by one until $k = N$; that cell is chosen at each step with conditional probability at least $\min(1, r)/(N\max(1, r))$, so the waiting time for $N - 1$ such divisions is dominated by a sum of geometric variables and is finite almost surely. This is the fixation probability of one uniformly placed mutant; the rate of somatic evolution under ongoing mutation studied in the source is a different quantity built from it. For comparison, a well-mixed Moran compartment gives the fitness-dependent probability $(1 - 1/r)/(1 - 1/r^N)$ for $r \ne 1$.

## Depends on

None.

## Proof depends on

- [Geometric number of trials](../../../../Probability/distributions/discrete/geometric-distribution/geometric-trials-pmf.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Linear compartment model of divisions, shifts and loss at the end of the array
2. Prefix property of the first-position lineage and almost sure takeover in finite time
3. Fitness-independent fixation probability of a uniformly placed mutant

## Sources

- [M. A. Nowak, F. Michor and Y. Iwasa, *The linear process of somatic evolution*, Proc. Natl. Acad. Sci. USA 100 (2003), 14966-14969](https://doi.org/10.1073/pnas.2535419100)
