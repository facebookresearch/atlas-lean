# Four diversity comparisons with 600 gene copies

On the fixed allele set $\{1,2,3\}$, let $p$ be a vector of real frequencies
with $p_i\ge 0$ and $\sum_i p_i=1$. Define heterozygosity by
$H(p)=1-\sum_i p_i^2$ and allelic richness by $A(p)=|\{i:p_i>0\}|$.
At the reference frequencies $p^{(0)}=(1/100,99/200,99/200)$, allele $1$
is rare. Its retention at a later snapshot is $R(p)=\mathbf 1_{\{p_1>0\}}$.
This records whether that particular allele is present, not which alleles
are rare at the later time.

- $(1/2,1/2,0)$ and $(2/3,1/6,1/6)$ both have $H=1/2$, but have richness
  $2$ and $3$.
- $(1/2,1/2,0)$ and $(9/10,1/10,0)$ both have richness $2$, but have
  $H=1/2$ and $H=9/50$.
- $(1/2,1/2,0)$ and $(0,1/2,1/2)$ have the same heterozygosity and
  richness, but retention $1$ and $0$.
- $(1/2,1/2,0)$ and $(1/3,1/3,1/3)$ both retain allele $1$, but have
  different heterozygosities ($1/2,2/3$) and richnesses ($2,3$).

Each of these vectors, including the reference $p^{(0)}$, can be represented
with $600$ gene copies: there are nonnegative integer counts $n_1,n_2,n_3$
with $\sum_i n_i=600$ and $p_i=n_i/600$ for each $i$.

## Depends on

- [Standard simplex](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/simplex.md) for the frequency vectors $p$.
- [Population gene diversity](../inbreeding-and-regular-systems-of-mating/gene-diversity-in-samples-of-relatives/population-gene-diversity.md) for $H$.
- [Positive support](../../systems-biology/metabolic-networks/elementary-flux-modes/positive-support.md) for the set of alleles with $p_i>0$.
- [Cardinality of a finite set](../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md) for $A$, the size of that support.
- [Indicator function](../../../Algebra/algebraic-identities/indicator-one.md) for $R$: does allele $1$ belong to the support?

## Proof depends on

- [Counting by summing indicators](counting-by-summing-indicators.md) for the number of positive frequencies.
- [Sum over three indices](sum-over-three-indices.md) for the frequency and count totals, sums of squares and indicator sums.

## Sources

The four comparisons and the representation with $600$ gene copies are
derived here from the definitions above. No external result about genetic
diversity is assumed.
