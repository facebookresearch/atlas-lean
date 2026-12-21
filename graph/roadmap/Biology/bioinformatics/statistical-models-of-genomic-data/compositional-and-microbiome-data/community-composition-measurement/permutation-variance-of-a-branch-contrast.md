# Permutation variance of a branch contrast

Pool two finite communities of sizes $A,B>0$ on a fixed rooted tree, with $N=A+B$ individuals counted with multiplicity. Condition on a branch having $K$ pooled descendants. Under the permutation null, exactly $A$ of the $N$ individuals are chosen uniformly without replacement for the first label. If $H$ of those have a descendant position on the branch, the difference of the two observed branch proportions is

$$Z=H/A-(K-H)/B.$$

For $0\le K\le N$ this signed contrast satisfies

$$\mathbb E[Z]=0,\qquad \operatorname{Var}(Z)=\frac{K(N-K)}{AB(N-1)}.$$

Indeed $H$ counts the [marked items in a uniform sample](../../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/marked-items-in-a-uniform-random-sample.md). Write $Z=NH/(AB)-K/B$ and substitute the hypergeometric mean $AK/N$ and variance. At $K=0$ or $K=N$, $Z$ is identically zero; its standard deviation cannot be used as a divisor. Branches of the tree need not be independent for this single-branch result.

## Depends on

## Proof depends on

- [Marked items in a uniform random sample](../../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/marked-items-in-a-uniform-random-sample.md)
- [First moment of the hypergeometric distribution](../../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/sum-mul-hypergeometric-real.md)
- [Variance of the hypergeometric distribution](../../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/sum-sq-sub-mean-mul-hypergeometric-real.md)

## Sources

- Q. Chang, Y. Luan and F. Sun, “Variance adjusted weighted UniFrac: a powerful beta diversity measure for comparing communities based on phylogeny,” *BMC Bioinformatics* 12 (2011), 118, Methods, “A novel variance adjusted weighted UniFrac (VAW-UniFrac) for comparing communities.” The permutation calculation concerns the signed difference before its absolute value is taken. [Journal article](https://doi.org/10.1186/1471-2105-12-118).
