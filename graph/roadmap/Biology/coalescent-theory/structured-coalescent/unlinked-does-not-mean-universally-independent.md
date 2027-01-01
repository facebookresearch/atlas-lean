# Genealogies at unlinked loci are conditionally independent given the pedigree

Coalescent likelihoods often treat unlinked loci as independent. In the fixed-pedigree model of Wakeley, King, Low and Ramachandran (2012, Methods), lineages percolate through one population pedigree by Mendelian transmission, and independent assortment is modelled by tracing each unlinked locus independently on the same pedigree, with free recombination between loci; hence, given the pedigree, the genealogies at unlinked loci are independent. The standard coalescent applied separately to unlinked loci instead implicitly draws a new random pedigree for every locus (their Introduction). Because all loci share one pedigree, independence of the genealogies at unlinked loci is a statement conditional on that pedigree. That they need not be independent once the pedigree is regarded as random and averaged over is shown, for coalescence times under partial selfing, in [selfing keeps unlinked coalescence times correlated](../two-locus-coalescent/linked-coalescence-times-under-partial-selfing/selfing-keeps-unlinked-coalescence-times-correlated.md).

## Depends on

- [Genealogies within a fixed pedigree](fixed-pedigree-versus-averaged-genealogy.md)
- [Regular conditional distribution (kernel form)](../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Independent random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Independence of measurable functions of independent random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)
- [Joint law of a finite independent family of random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Correlation of unlinked coalescence times under partial selfing](../two-locus-coalescent/linked-coalescence-times-under-partial-selfing/selfing-keeps-unlinked-coalescence-times-correlated.md)
- [Zero covariance and correlation of independent square-integrable random variables](../../../Probability/moments/variances-and-covariances/covariance-of-random-variables/covariance-correlation-eq-zero-of-indep.md)

## Expansion

1. The genealogy at each locus as a measurable function of the fixed pedigree and the Mendelian choices at that locus.
2. The correspondence between applying the coalescent separately at each locus and drawing an independent pedigree for each locus.
3. The multilocus likelihood under a shared random pedigree compared with the product of the separately averaged single-locus likelihoods.

## Sources

- J. Wakeley, L. King, B. S. Low and S. Ramachandran, Gene genealogies within a fixed pedigree, and the robustness of Kingman's coalescent, Genetics 190 (2012), 1433–1445, Introduction and Methods. <https://doi.org/10.1534/genetics.111.135574>
