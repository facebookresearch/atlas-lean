# Time grid and hidden states of PSMC

In the pairwise sequentially Markovian coalescent (PSMC), the hidden
state at a genomic bin records the time interval containing the time to
the most recent common ancestor (TMRCA) of the two copies there. The
observation records the bin's heterozygosity or is missing.

Let $N_0>0$ be the reference population size. Time is measured in units
of $2N_0$ generations. For a positive time horizon $T_{\max}$ in these
units and a positive integer $n$, the finite grid used by Li and Durbin is

$$
t_i=0.1\left(\exp\left(\frac{i}{n}\log(1+10T_{\max})\right)-1\right),
\qquad 0\le i\le n.
$$

The relative effective size $\lambda(t)=N_e(t)/N_0$, where $N_e(t)$ is the
effective population size at time $t$, is constant within each atomic
interval. A grouping of consecutive intervals assigns one size parameter
to all intervals of each group.

## Depends on

- [Hidden Markov model](../../hidden-markov-models/hmm.md)
- [PSMC observations from a diploid consensus](bin-observations.md)

## Proof depends on

None.

## Sources

- H. Li and R. Durbin, [*Inference of Human Population History From Whole Genome Sequence of A Single Individual*](https://pmc.ncbi.nlm.nih.gov/articles/PMC3154645/), PMC author manuscript, Fig. 1a (state and observation), Online Methods, [PSMC overview](https://pmc.ncbi.nlm.nih.gov/articles/PMC3154645/#S7) and [time scaling](https://pmc.ncbi.nlm.nih.gov/articles/PMC3154645/#S8) (relative size and units), and [parameter fitting](https://pmc.ncbi.nlm.nih.gov/articles/PMC3154645/#S9), first paragraph (finite grid and grouping); published version: *Nature* 475 (2011), 493–496 (not read; unverified).
