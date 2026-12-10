# Context-dependent trinucleotide substitution rates from a close outgroup

Let the state of an aligned position be its trinucleotide context $a = (A_{i-1}, A_i, A_{i+1})$, one of $64$ states. Given the corrected probabilities $p(a \to b)$ of the substitutions $a \to b$ on the focal lineage, the number $N_a$ of ancestral bases and the numbers $\mathrm{ins}(k)$ and $\mathrm{del}(k)$ of insertions and deletions of size $k$ observed on it, the model has

- the rate matrix $Q(a, b) = p(a \to b)$ for $a \ne b$ and $Q(a, a) = -\sum_{b \ne a} Q(a, b)$, so that each row sums to $0$ ($p(a \to a)$ is not used, and $p$ need not be symmetric);
- the transition matrix $P(t) = e^{tQ}$ over a branch of length $t$, in units of the focal lineage;
- along such a branch, to first order in $t$, the insertion value $t\,\mathrm{ins}(k)\,n / N_a$ for an insertion of size $k$ in a window of $n$ positions, and the deletion value $t\,(k + n - 1)\,\mathrm{del}(k) / N_a$ for a deletion of size $k$ overlapping that window (with $k + n - 1 = 0$ when $k = n = 0$, and both values $0$ when $N_a = 0$).

## Remarks

Asthana et al. estimate the model from three closely related genomes (Methods, "Estimation of mutation rates"). The substitution rate between human and chimpanzee is so low that double substitutions at a site on the human lineage are negligible, so the transition matrix can be estimated by counting; baboon, as the outgroup, gives the ancestral state and the direction of each substitution by parsimony, with a correction for the non-parsimonious configurations that its much longer divergence makes likelier. The frequency of every trinucleotide within background positions of the aligned sequences is counted, ignoring triples that contain gaps, and the corrected trinucleotide substitution rates of the human lineage are the $p(a \to b)$. Assuming that the human lineage is short enough that multiple mutation events at a site are unlikely, the source takes $Q$, "if scaled to a unit time", to be "the instantaneous rate matrix for the human lineage", and computes $e^{tQ}$ by the Padé approximation. Its gap model (Methods, "Gap model") counts, from the same alignments with baboon as the outgroup, the insertions and deletions of each size class ($1$, $2$, $3$ or more than $3$) on the human lineage and the number $N_a$ of ancestral bases. As indels are "more than an order of magnitude less frequent than substitutions", it assumes no double hits on a branch, so that the probability of an indel event scales linearly with time.

The source calls $\mathrm{ins}(k)\,n / N_a$ the "frequency" of an insertion of size $k$ in a window of size $n$, and $(k + n - 1)\,\mathrm{del}(k) / N_a$ "the probability of seeing a deletion of size $k$ at a single site"; the statement reads the deletion value as that of a deletion overlapping the window.

The model has these properties:

- $P'(0) = Q$: $Q$ is the instantaneous rate matrix of the transition matrices.
- When $p(a \to b) \ge 0$ for all $a \ne b$, $Q$ is a rate matrix and $P(t)$ is row-stochastic for every $t \ge 0$, so a single counting matrix gives the transition matrices of every branch length.
- The indel values are probabilities only where they lie in $[0, 1]$: they are nonnegative for $t \ge 0$, and for $N_a > 0$ the insertion value is at most $1$ exactly when $t\,\mathrm{ins}(k)\,n \le N_a$, and the deletion value exactly when $t\,(k + n - 1)\,\mathrm{del}(k) \le N_a$.

Restricting to closely related genomes trades statistical depth for identifiability: with multiple hits negligible, the transition matrix is a direct count rather than the solution of a likelihood problem in $64 \times 63$ free parameters, which deep-phylogeny estimation would require. The source uses a first-order model of dependence on neighbouring positions, as "a higher-order model would have been both unnecessary (unpublished data) and more computationally intensive", while ignoring context does much worse: in the source's comparison with the context-dependent matrix of Siepel and Haussler, a matrix estimated without context dependence under the HKY85 model "fares much worse" ($R^2 = 0.25$, against $R^2 = 0.96$ for the source's own).

## Sources

- S. Asthana, M. Roytberg, J. Stamatoyannopoulos and S. Sunyaev, "Analysis of sequence conservation at nucleotide resolution", PLoS Computational Biology 3 (2007), e254, Methods ("Estimation of mutation rates", "Gap model"), <https://doi.org/10.1371/journal.pcbi.0030254>, PMCID PMC2230682.
