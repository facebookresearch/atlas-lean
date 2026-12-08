# Score Identities

A score `lod` satisfies these identities when, for every allele law `p`, error law `error` and
allele calls `g` and `h`: the score is `0` if any call is missing; if both genotypes are called and
their IBD and non-IBD probabilities are both positive, it is the base-ten logarithm of their ratio;
if the IBD probability is `0` and the non-IBD probability is positive, it is minus infinity; and for
finitely many markers whose called genotype pairs all have positive non-IBD probability, the sum of
the scores is the base-ten logarithm of the product of the markers' likelihood ratios, or minus
infinity when that product is `0`. A zero non-IBD probability leaves the score unspecified.
