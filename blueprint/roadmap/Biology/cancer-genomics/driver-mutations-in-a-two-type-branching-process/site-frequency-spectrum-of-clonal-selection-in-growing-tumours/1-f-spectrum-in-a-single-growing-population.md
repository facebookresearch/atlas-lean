# 1/f spectrum in a single growing population

This page is about a tumour made of a single exponentially growing type of cells that accumulate neutral mutations. It asks how many of those mutations reach a given frequency in the population, as the one-type counterpart of the spectrum of neutral type-1 mutations in the two-type model.

**Setting.** A single type of cells grows exponentially with net rate $\lambda>0$, so its size at time $s$ is $N(s)\approx\bar Ve^{\lambda s}$ for a positive random constant $\bar V$. Every cell acquires neutral mutations at rate $\nu$ during its lifetime (infinitely many sites). The frequency of a mutation is the fraction of cells that carry it, and $0<f<1$.

**Theorem.** As for neutral type-1 mutations in the two-type model, the same $1/f$ law holds for neutral mutations of a single exponentially growing type: the number of neutral mutations that reach frequency at least $f$ is asymptotically $\nu/(\lambda f)$.

## Expansion

Mutations accumulate at rate $\nu N(s)$ with $N(s)\approx\bar Ve^{\lambda s}$, so by time $t$ there are about $\nu\bar Ve^{\lambda t}/\lambda$ of them. A mutation that arose when the population had size $N$ ends at frequency about $1/N$. The mutations at frequency at least $f$ therefore arose before $N=1/f$, which gives $\nu/(\lambda f)$.

## Sources

- H.-R. Tung, R. Durrett, "Signatures of neutral evolution in exponentially growing tumors: A theoretical perspective", PLoS Computational Biology 17 (2021) e1008701, Methods, Simple derivations of the 1/f spectrum, Eq. (8), <https://doi.org/10.1371/journal.pcbi.1008701>, PMCID PMC7904140.
