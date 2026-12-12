# Morton's sequential test for linkage

Accumulating LOD scores across families gives Wald's sequential probability ratio test for linkage; stopping at LOD 3 or minus 2 controls error probabilities and makes LOD 3 correspond to a posterior false-positive rate near five percent.

Let families contribute independent log10 likelihood ratios $Z_k(\theta)=\log_{10}\{L_k(\theta)/L_k(\tfrac12)\}$ for a fixed alternative recombination fraction $\theta<\tfrac12$, and let $S_n=\sum_{k\le n}Z_k(\theta)$.

**Theorem (Morton, 1955).** Under the hypotheses above, stopping when $S_n\ge A$ (linkage) or $S_n\le B$ (no linkage) with $A=3$, $B=-2$ is a sequential probability ratio test with error rates satisfying

$$
\alpha\le10^{-A},\qquad \beta\le10^{B},
$$

and with prior probability of linkage about $0.02$ between two random loci, a LOD of 3 corresponds to a posterior probability of no linkage near $0.05$.

## Depends on

None.

## Proof depends on

- [The Lander–Green forward recursion](../../family-based-and-pedigree-methods/lander-green-multipoint-pedigree-likelihood/likelihood-eq-forward.md)
- [Neyman–Pearson lemma](../../../../Probability/hypothesis-testing/neyman-pearson-dominated-two-simple.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. LOD scores for linkage in families.
2. Wald SPRT boundaries and error bounds.
3. Posterior interpretation of the LOD 3 criterion.

## Sources

- N. E. Morton, *Sequential tests for the detection of linkage*, American Journal of Human Genetics 7 (1955), 277-318.
- [K. Lange, Mathematical and Statistical Methods for Genetic Analysis, 2nd ed., Springer (2002)](https://doi.org/10.1007/978-0-387-21750-5)
