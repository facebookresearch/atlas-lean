# Imputed dosage from diploid genotype probabilities

At an untyped biallelic marker, let $p_g$ be the posterior probability of
$g$ copies of a specified allele, for $g\in\{0,1,2\}$. Thus the $p_g$ are
nonnegative real numbers with $p_0+p_1+p_2=1$. The imputed dosage, the
posterior expectation of this count, satisfies

$$
0\le \sum_{g=0}^2 g\,p_g=p_1+2p_2\le 2.
$$

## Depends on

- [Expectation under a finite weight](../../../Probability/moments/finite-probability-moments-least-squares-and-mod/expectation.md)

## Proof depends on

- [Termwise comparison of finite sums](../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md)
- [Expectation of a constant](../../../Probability/moments/finite-probability-moments-least-squares-and-mod/expectation-const.md)

## Sources

- C. Palmer and I. Pe’er, [*Bias Characterization in Probabilistic Genotype Data and Improved Signal Detection with Multiple Imputation*](https://pmc.ncbi.nlm.nih.gov/articles/PMC4910998/), PLOS Genetics 12 (2016), e1006091, Introduction (expected allele count) and Methods, “Standard Analysis Methods”, first paragraph (dosage formula and range).
