# Trans-dimensional proposals for ancestral recombination graphs

Samplers of ancestral recombination graphs from their posterior move between graphs with different numbers of recombination or conversion events, so the number of event times, and hence the dimension of the state, changes between states. In Vaughan et al.'s sampler for the ClonalOrigin model (2017, Appendix), each step draws a proposal kernel $q_w$ from a fixed weighted family and accepts $x'$ with probability

$$\alpha_w(x' \mid x) = 1 \wedge \frac{\pi(x')}{\pi(x)}\, h_w(x' \mid x)$$

(equation (A1)), where the Hastings–Green factor $h_w$ is determined by the proposal and makes the chain reversible; among the operators, Add/Remove moves add or delete a conversion that mirrors an existing clonal-frame edge, or a pair of conversions forming a detour, each chosen with probability $1/2$, and each operator is given with its factor. In ARGweaver (Rasmussen et al. 2014), re-threading a single sequence is an exact Gibbs step under the discretized model, but re-threading an internal subtree is not: the number of ways of removing internal branches depends on the current graph, so the Hastings ratio differs from one and a general Metropolis–Hastings step with rejection is used, with acceptance rates of about 40% on typical human data. In SINGER, sub-graph pruning and re-grafting proposals are accepted by a Metropolis–Hastings rule whose acceptance probability, assuming the threading samples approximately from the posterior, is typically much higher than that of previous proposals (Deng, Nielsen and Song 2025, Methods).

## Expansion

1. Specify a reference measure on each event-count stratum, including how the measure treats unordered conversions and discrete and continuous graph coordinates.
2. Derive the Hastings–Green acceptance rule (A1) for moves between strata, stating the dimension-matching condition and the absolute Jacobian determinant of the change of variables.
3. Specify both ClonalOrigin Add/Remove variants (a conversion mirroring a clonal-frame edge and a pair forming a detour), compute their Hastings–Green factors, and establish reversibility of each paired move with respect to the posterior.
4. Specify the ARGweaver internal-subtree removal and re-threading proposal and derive its Metropolis–Hastings ratio from the forward and reverse removal probabilities.
5. Explain how time discretization and the sequentially Markov prior delimit the ARGweaver posterior relative to the full coalescent with recombination, and how the clonal-frame restriction delimits the ClonalOrigin posterior relative to the full coalescent with gene conversion.

## Depends on

- [ClonalOrigin graphs as clonal frames with conversions](clonalorigin-graph-state.md)
- [Conditional conversion-count law in ClonalOrigin](clonalorigin-conversion-count.md)
- [Discretized sequentially Markov coalescent and ARG threading](../../../genomic-inference-of-genealogies-and-demography/genome-wide-genealogy-inference/discretized-sequentially-markov-coalescent-and-arg-threading.md)

## Proof depends on

- [Metropolis–Hastings samplers over genealogies](mcmc-invariance.md)

## Sources

- T. G. Vaughan, D. Welch, A. J. Drummond, P. J. Biggs, T. George and N. P. French, Inferring ancestral recombination graphs from bacterial genomic data, Genetics 205 (2017), 857–870, Appendix (equation (A1) and the Add/Remove operators). <https://doi.org/10.1534/genetics.116.193425>
- M. D. Rasmussen, M. J. Hubisz, I. Gronau and A. Siepel, Genome-wide inference of ancestral recombination graphs, PLoS Genet. 10 (2014), e1004342, section on subtree threading. <https://doi.org/10.1371/journal.pgen.1004342>
- Y. Deng, R. Nielsen and Y. S. Song, Robust and accurate Bayesian inference of genome-wide genealogies for hundreds of genomes, Nat. Genet. 57 (2025), 2124–2135, Methods (SGPR). <https://doi.org/10.1038/s41588-025-02317-9>
