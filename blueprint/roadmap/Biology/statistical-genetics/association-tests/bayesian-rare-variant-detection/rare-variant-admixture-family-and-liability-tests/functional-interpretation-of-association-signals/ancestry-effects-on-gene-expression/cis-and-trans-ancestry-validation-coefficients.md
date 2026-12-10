# Cis and trans ancestry validation coefficients

This page asks how the heritable part of expression differences between two source populations divides, in admixed samples, between ancestry at the expressed gene itself (cis) and ancestry elsewhere in the genome (trans).

Let $e_{gs}$ be the normalized expression of gene $g$ in sample $s$, and $\theta_s \in [0,1]$ the genome-wide proportion of ancestry from population 1 ($\theta_s = 1$ for samples of population 1, $0$ for population 2, fractional for admixed samples). Let $a_g$ be the mean expression difference between the two populations. Let $\gamma_{gs}$ be the proportion of ancestry from population 1 at the location of gene $g$ in sample $s$, which is $0$, $1/2$ or $1$ for $0$, $1$ or $2$ chromosomes from population 1. Let $\nu_{gs}$ be the residual contribution to $e_{gs}$ that ancestry does not predict. The coefficients $c_{\mathrm{cis}}$ and $c_{\mathrm{trans}}$ are single coefficients shared by all genes, applied to cis (local) and trans (genome-wide) ancestry respectively.

**Definition.** With $\gamma_{gs}$ the local ancestry of sample $s$ at gene $g$, the cis–trans extension for admixed samples is

$$e_{gs} = c_{\mathrm{cis}}\, a_g \gamma_{gs} + c_{\mathrm{trans}}\, a_g \theta_s + \nu_{gs},$$

and the proportion of heritable population differences due to cis variants is $\pi_{\mathrm{cis}} = c_{\mathrm{cis}}/(c_{\mathrm{cis}} + c_{\mathrm{trans}})$.

## Expansion

The source obtains $c_{\mathrm{cis}} = 0.05$, $c_{\mathrm{trans}} = 0.38$ and $\pi_{\mathrm{cis}} \approx 12\%$ in African Americans.

## Sources

- A. L. Price, N. Patterson, D. C. Hancks, S. Myers, D. Reich, V. G. Cheung and R. S. Spielman, "Effects of cis and trans genetic ancestry on gene expression in African Americans", *PLoS Genetics* 4 (2008), e1000294, Materials and Methods, section "Validation Coefficients c_cis and c_trans", and Results, section "Effects of cis versus trans Ancestry on Gene Expression in African Americans", <https://doi.org/10.1371/journal.pgen.1000294> (PMC2586034).
