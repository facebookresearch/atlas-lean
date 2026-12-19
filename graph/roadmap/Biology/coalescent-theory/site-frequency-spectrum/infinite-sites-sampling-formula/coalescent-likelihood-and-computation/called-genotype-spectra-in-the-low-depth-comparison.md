# Called-genotype spectra in the low-depth comparison

**Definition (Nielsen et al., “Probabilistic methods” and Figure 4 caption).** Let $\mathcal S$ be a finite set of genomic sites in a sample of diploid individuals, each with two chromosome copies at each site. For individual $i$ at site $s$, let $X_{i,s}$ be the read data, $G_{i,s}$ the unknown genotype, and $q_{i,s}(g)=\Pr(G_{i,s}=g\mid X_{i,s})$ the posterior probability of candidate genotype $g$ under the chosen genotype model and prior. A candidate diploid genotype specifies an unordered pair of alleles, with repetition allowed.

- **Maximum-posterior calling:** Select a candidate genotype that maximizes $q_{i,s}(g)$. Break ties by taking the first maximizer in a fixed order on the candidates.
- **Thresholded calling:** Select the genotype $g$ with $q_{i,s}(g)>0.95$ if one exists; otherwise leave the genotype uncalled. At most one candidate can exceed the cutoff because $0.95>1/2$ and the posterior probabilities sum to one.

For either rule, let $n_s$ be the number of called chromosome copies at $s$: a called genotype supplies two copies and an uncalled genotype supplies none. Let $p_{\mathrm{SNP}}(s)$ be the posterior probability that $s$ harbors a SNP, given the data used for the site-level assessment. The unfiltered site set is $S=\{s\in\mathcal S:n_s\ge20\}$. The SNP-filtered site set is $S=\{s\in\mathcal S:n_s\ge20,\ p_{\mathrm{SNP}}(s)>0.95\}$. The site cutoff selects sites; the genotype cutoff determines which copies can be sampled.

At each $s\in S$, fix a counted allele $a_s$ before subsampling and let $T_s$ be a uniformly chosen 20-element subset of the $n_s$ called chromosome copies. The copies are distinct sampling units even when they carry the same allele. Let $K_s$ be the number of copies in $T_s$ carrying $a_s$. This counts a designated allele, not the minor allele of the subsample, so the realized histogram has bins

$$
H_k=\bigl|\{s\in S:K_s=k\}\bigr|,\qquad k=0,\ldots,20.
$$

[Hypergeometric projection of the site-frequency spectrum](../../expected-site-frequency-spectrum/spectrum-subsampling-operator.md) averages the bin contributions over these without-replacement draws; $H_k$ tallies the selected subsets instead. The tie order, counted-allele labels, and uniform draw make the definition explicit without attributing those implementation choices to Figure 4.

**Example (Nielsen et al., Figure 4 and caption).** The simulation used 50 megabases of sequence for 50 individuals, with Poisson sequencing depth averaging $4\times$ per individual, per-site error rate $0.003$, and 2% variable sites. Because one method left missing data, the comparison used 20 chromosomes for all methods. Panel (a) used the unfiltered site set and panel (b) applied the SNP-probability filter. The call-based spectra tended to overcount singletons relative to the true spectrum. Priors or filters biased against singletons can reduce or remove this excess, though they typically introduce other biases. For an alternative that retains allele-count uncertainty, see [EM estimation of the sample allele frequency spectrum](../../../../statistical-genetics/variant-calling-and-interpretation/genotype-likelihoods-from-sequencing-data/em-estimate-of-the-allele-frequency-spectrum.md).

## Depends on

- [Hypergeometric projection of the site-frequency spectrum](../../expected-site-frequency-spectrum/spectrum-subsampling-operator.md)

## Sources

- R. Nielsen, J. S. Paul, A. Albrechtsen and Y. S. Song, Genotype and SNP calling from next-generation sequencing data, Nat. Rev. Genet. 12 (2011), 443–451, “Genotype and SNP calling,” subsection “Probabilistic methods,” and “Incorporating genotype uncertainty in analyses of NGS data,” Figure 4 and caption. <https://doi.org/10.1038/nrg2986>
