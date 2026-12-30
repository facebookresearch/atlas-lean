# Likelihood comparison by disjoint log-likelihood intervals

Consider two trees $T_1,T_2$ for the same alignment of $m\ge 0$ independent sites.
For $k\in\{1,2\}$ let $L_{k,s}>0$ be the likelihood of site $s$ on $T_k$ and let
$A_k$ be the likelihood of the full alignment on that tree. Let $[l_k,u_k]$ be a closed
real interval enclosing $\sum_{s=1}^m\log L_{k,s}$, with natural logarithms. This includes
the rounded enclosures $[S_1-R,S_1+R]$ computed separately for each tree.

The rule selects $T_2$ if $u_1<l_2$, selects $T_1$ if $u_2<l_1$, and returns no decision
otherwise. Every selection is sound:

$$
u_1<l_2\ \Longrightarrow\ A_1<A_2,\qquad
u_2<l_1\ \Longrightarrow\ A_2<A_1.
$$

Intervals sharing even one endpoint give no decision. For $m=0$ both likelihoods are $1$
and both intervals contain $0$.

## Depends on

- [Likelihood of an alignment of independent columns](../phylocsf-coding-classifier/align-lik.md)
- [Rounded log-likelihood enclosure from site intervals](rounded-log-likelihood-from-site-intervals.md)

## Proof depends on

- [Likelihood of independent sites is the product of site likelihoods](sum-prod-site-weight-eq-prod-likelihood.md)
- [Real logarithm of a finite product](../../../../Economics/asset-pricing-and-financial-risk/part-01/asset-and-portfolio-returns/total-log-return-eq-sum.md)
- Mathlib's `Real.log_lt_log_iff`.

## Expansion

- Source check: compare the site likelihood convention with Felsenstein (1981), pp. 368–376.

## Sources

- J. Felsenstein, *Evolutionary trees from DNA sequences: a maximum likelihood approach*, Journal of Molecular Evolution 17 (1981), 368–376 (likelihood convention).
- Mathlib v4.36.0, `Real.log_prod` and `Real.log_lt_log_iff` (logarithms of positive products and strict order). The comparison rule is derived here.
