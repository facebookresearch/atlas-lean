# 1/f spectrum of neutral type-1 mutations

This page is about the neutral mutations that arise in the advantageous type-1 cells of the two-type model of a growing tumour. It asks how many of those mutations reach a given frequency within the type-1 population.

**Model.** Type-0 tumour cells divide at rate $a_0$ and die at rate $b_0$, with $\lambda_0=a_0-b_0>0$. Each type-0 cell mutates to an advantageous type 1 at rate $u_1$, and type-1 cells grow with net rate $\lambda_1>\lambda_0$. Every cell also acquires neutral mutations at rate $\nu$ during its lifetime (infinitely many sites). Idealise the type-0 population as $Z_0^*(t)=V_0e^{\lambda_0t}$ for all $t\in\mathbb R$, with $V_0$ exponential of rate $\lambda_0/a_0$, and take $a_0=a_1=1$. The frequency of a mutation within the type-1 population is the fraction of type-1 cells that carry it, and $0<f<1$.

**Theorem.** The number of neutral mutations arising in type-1 cells that reach frequency at least $f$ within the type-1 population is asymptotically $\nu/(\lambda_1f)$, a $1/f$ law.

## Expansion

For the $1/f$ law, write $N(s)$ for the type-1 population, $\lambda=\lambda_1$, and $\bar V$ for a positive random constant. Mutations accumulate at rate $\nu N(s)$ with $N(s)\approx\bar Ve^{\lambda s}$, so by time $t$ there are about $\nu\bar Ve^{\lambda t}/\lambda$ of them. A mutation that arose when the population had size $N$ ends at frequency about $1/N$. The mutations at frequency at least $f$ therefore arose before $N=1/f$, which gives $\nu/(\lambda f)$.

## Sources

- H.-R. Tung, R. Durrett, "Signatures of neutral evolution in exponentially growing tumors: A theoretical perspective", PLoS Computational Biology 17 (2021) e1008701, Site frequency spectrum, Theorem 2; Methods, Proof of Theorem 2, <https://doi.org/10.1371/journal.pcbi.1008701>, PMCID PMC7904140.
