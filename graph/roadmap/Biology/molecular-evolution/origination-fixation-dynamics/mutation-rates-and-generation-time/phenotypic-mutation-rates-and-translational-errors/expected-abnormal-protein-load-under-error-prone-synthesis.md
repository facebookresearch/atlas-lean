# Expected abnormal-protein load under error-prone protein synthesis

A cell has $K$ genes; gene $i$ encodes $n_i$ amino acids and $y_i$ functional copies of its protein are needed per cell cycle. Each codon is synthesized wrongly, producing a nonfunctional protein, independently with probability $u\in(0,1)$, the phenotypic mutation rate. The gene is expressed until $y_i$ functional proteins exist. Then the number $x_i$ of nonfunctional proteins of gene $i$ made along the way is negative binomial: the number of failures before the $y_i$-th success in trials with success probability $(1-u)^{n_i}$. Hence

$$\mathbb E\,x_i=y_i\,\frac{1-(1-u)^{n_i}}{(1-u)^{n_i}},\qquad \bar x=\sum_i n_i\,\mathbb E\,x_i=\sum_i n_i y_i\bigl[(1-u)^{-n_i}-1\bigr],$$

where $\bar x$ is the expected number of amino acids spent on abnormal proteins.

## Depends on

- [Negative binomial mass function with real shape](../../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/negative-binomial/neg-binomial-pmf.md)

## Proof depends on

- [Mean in the success-probability parametrization](../../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/has-sum-mul-neg-binomial-pmf.md)

## Remarks

**The source's version.** Willensdorfer, Bürger and Nowak derive the formula for $\bar x$ as their Equation (7) (p. 2061) and continue with an approximation, which the statement above does not state: "For $u n_i < 1$, we obtain $\bar x \approx u\sum_i n_i^2 y_i$" (Equation (8), p. 2061; Results, "Evolving Mutation Rates"). Of its accuracy they write, for the yeast data of their Figure 2: "As one can see, the linear approximation becomes inaccurate if u > 5 × 10−4, and x̄ begins to grow exponentially with u. Consequently, even a small increase in u will cause a tremendous increase in x̄." (Results, "Simulating the Evolution of Mutation Rates"); and in their Introduction, that the estimate $5\times10^{-4}$ of the global phenotypic mutation rate "is at a value where the amount of erroneous proteins begins to increase exponentially with the mutation rate".

## Expansion

The negative binomial mean is $y(1-q)/q$ with $q=(1-u)^{n_i}$. With yeast protein lengths and abundances, the source finds the linear approximation becomes inaccurate for $u>5\times10^{-4}$ and $\bar x$ then rises steeply: "Even if abnormal proteins are not very costly, the rapid increase in $\bar x$ prevents a further increase of $u$" (Results, "Simulating the Evolution of Mutation Rates"). The source finds that, for $u$ below about $5\times10^{-4}$, the load comes mainly from highly expressed genes, and above it increasingly from long proteins: the weighted average expression level "begins to decrease at u = 5 × 10−4 because large proteins, instead of highly expressed proteins, begin to increasingly contribute to the amount of abnormal proteins in the cell" ("Components of $\bar x$", Figure 3). Splitting $n_i\mathbb E x_i$ into length $n_i$, expression $y_i$ and the per-functional-protein failure factor at $u = 5\times10^{-4}$, it concludes that "the fact that few genes contribute to most of the abnormal proteins in a cell is due to differences in expression levels rather than differences in protein length" (Figure 4). In the source's Discussion: "According to our model (Equation 7) and the data from yeast (see Materials and Methods), $2.4 \times 10^{-4}$ to $6.1 \times 10^{-4}$ deleterious amino acid substitutions per codon would result in the synthesis of 15% to 35% nonfunctional proteins."

## Sources

- M. Willensdorfer, R. Bürger and M. A. Nowak, "Phenotypic mutation rates and the abundance of abnormal proteins in yeast", PLoS Computational Biology 3 (2007), e203, Introduction; Results, "The Model" (the setting), "Evolving Mutation Rates" (the negative binomial law of $x_i$ and Equations (7) and (8), p. 2061), "Simulating the Evolution of Mutation Rates" (the accuracy of Equation (8)) and "Components of $\bar x$"; and Discussion (15% to 35% nonfunctional proteins), <https://doi.org/10.1371/journal.pcbi.0030203> (PMC2082502).
