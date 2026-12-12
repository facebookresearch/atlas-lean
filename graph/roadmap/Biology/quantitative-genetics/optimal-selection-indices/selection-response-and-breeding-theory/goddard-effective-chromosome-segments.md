# Goddard's effective number of chromosome segments and genomic selection accuracy

In a population of effective size $N_e$ with genome length $L$ Morgans, marker-based relationships behave as if the genome had $M_e=2N_eL/\ln(4N_eL)$ independent segments, which determines the expected accuracy of genomic prediction.

Let a randomly mating population have effective size $N_e$ and total genome length $L$ Morgans with $4N_eL>1$, let marker density be high enough to capture all chromosome segments, and let a training set of size $N$ record a trait of heritability $h^2\in(0,1]$.

**Theorem (Goddard, 2009).** Under the hypotheses above the variance of realized relationships corresponds to the effective number of independent chromosome segments

$$
M_e=\frac{2N_eL}{\ln(4N_eL)},\qquad r^2\approx\frac{Nh^2}{Nh^2+M_e}.
$$

The accuracy formula is the large-sample approximation for unrelated selection candidates and treats segment effects as independent.

## Depends on

None.

## Proof depends on

- [Daetwyler–Dudbridge formula](../../../statistical-genetics/genomic-prediction-from-summary-statistics/accuracy-sq-eq-of-s2.md)
- [The GRM is unbiased for twice the kinship](../../genomic-relationship-matrices/integral-grm.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Variance of realized IBD/LD-based relationships.
2. Derivation of M_e from linkage disequilibrium decay.
3. Accuracy of genomic prediction as a function of N h^2 / M_e.

## Sources

- [M. Goddard, *Genomic selection: prediction of accuracy and maximisation of long term response*, Genetica 136 (2009), 245-257](https://doi.org/10.1007/s10709-008-9308-0)
