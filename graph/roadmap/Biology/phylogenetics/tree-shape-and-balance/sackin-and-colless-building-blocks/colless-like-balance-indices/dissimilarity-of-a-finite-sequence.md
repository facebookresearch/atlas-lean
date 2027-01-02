# Dissimilarity of a finite sequence

A *dissimilarity* is a map $D$ from the non-empty finite sequences of real numbers to $\mathbb R_{\ge 0}$ that is invariant under permuting the entries, $D(x_1, \dots, x_k) = D(x_{\sigma(1)}, \dots, x_{\sigma(k)})$ for every permutation $\sigma$, and vanishes exactly on constant sequences: $D(x_1, \dots, x_k) = 0$ if and only if $x_1 = \dots = x_k$. Examples are the mean deviation from the median, the sample variance and the sample standard deviation of $x = (x_1, \dots, x_k)$:

$$
\mathrm{MDM}(x) = \frac1k\sum_{i=1}^k |x_i - \operatorname{Median}(x)|,\qquad
\mathrm{var}(x) = \frac{1}{k-1}\sum_{i=1}^k (x_i - \bar x)^2 \ \text{for } k \ge 2,\qquad
\mathrm{sd}(x) = \sqrt{\mathrm{var}(x)},
$$

with $\bar x$ the mean, and with the convention $\mathrm{var}(x) = \mathrm{sd}(x) = 0$ for a single entry ($k = 1$), where the sample formula has the denominator $0$. With this convention all three are dissimilarities; it is the convention of `sampleVar` and `sampleSd` in the library module `library/Domains/Biology/Phylogenetics/CollessLikeIndices.lean`, where `isDissimilarity_mdm_sampleSd_sampleVar` states that they are dissimilarities.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Mir, L. Rotger and F. Rosselló, "Sound Colless-like balance indices for multifurcating trees", *PLoS ONE* 13(9) (2018) e0203401, Methods, Definition 4, Propositions 6–8, Definition 9, Lemma 10 and Propositions 16–17. <https://doi.org/10.1371/journal.pone.0203401> (PMC6155497)
