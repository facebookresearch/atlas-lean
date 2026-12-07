# T1 rare-variant burden test

This page defines the T1 test, a gene-level burden test that asks whether the rare coding variants of one gene, taken together, are carried more (or less) often by disease cases than by controls.

Cases are sequenced individuals with the disease and controls are sequenced individuals without it. The sample minor allele frequency of a variant is the frequency of its less common allele among the sequenced samples, not in the population. Qualifying variants are the variants of a chosen functional class: nonsynonymous variants, nonsynonymous variants without the missense alleles that a prediction tool annotates as benign (deleterious-predicted), or disruptive variants (nonsense, frameshift indel, splice-site). A carrier is an individual with at least one qualifying variant in the gene. A phenotype permutation reassigns the case and control labels at random. Stratified by ancestry means that the labels are permuted only within each ancestry group, and the significance is the fraction of permutations whose carrier difference is at least as large as the observed one.

**Definition (T1 burden test).** Collapse, within a gene, all qualifying variants (for example nonsynonymous, deleterious-predicted or disruptive) with sample minor allele frequency below $1\%$, and compare the number of carriers in cases and controls, with significance from phenotype permutations stratified by ancestry.

## Depends on

None.

## Proof depends on

None.

## Expansion

Power calculations for the T1 test must account for the fact that oversampling cases and sampling noise push some causal alleles with population frequency below $1\%$ above the sample-frequency cutoff.

## Sources

- R. Do, N. O. Stitziel, H.-H. Won, A. B. Jørgensen, S. Duga, P. Angelica Merlini et al., "Exome sequencing identifies rare LDLR and APOA5 alleles conferring risk for myocardial infarction", Nature (2015), Methods "Rare Variant Association Analysis" and "Sample Size Extrapolations and Power Calculations for Burden of Rare Variants", <https://doi.org/10.1038/nature13917>, PMCID PMC4319990.
