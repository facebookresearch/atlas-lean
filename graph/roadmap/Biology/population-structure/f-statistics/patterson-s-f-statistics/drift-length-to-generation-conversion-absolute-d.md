# Converting neutral lineage f2 to population-scaled generations

Consider a finite ancestor-to-descendant lineage without admixture,
mutation or selection. Edge $e$ has integer $t_e\ge0$ generations of
binomial drift with integer $M_e\ge2$ gene copies. Let
$H_0=2\mathbb E[p_{\rm anc}(1-p_{\rm anc})]>0$. Then

$$f_2(\mathrm{anc},\mathrm{desc})
 =\tfrac12H_0\left(1-\prod_e(1-1/M_e)^{t_e}\right)<H_0/2,$$

and the natural-log transform is exactly

$$-\log(1-2f_2/H_0)=\sum_e t_e[-\log(1-1/M_e)].$$

It is additive in size-adjusted generations. The elementary bounds give

$$\sum_e\frac{t_e}{M_e}
 \le-\log(1-2f_2/H_0)
 \le\sum_e\frac{t_e}{M_e-1}.$$

Thus the approximation by $\sum_e t_e/M_e$ is controlled when the copy
counts are large. A positive-length edge with $M_e=1$ fixes the allele,
gives $f_2=H_0/2$ and makes this logarithmic transform infinite.
A zero-step edge, even with $M_e=1$, does not do so.

## Depends on

- [$f_2$ statistic](f2.md): the expected squared difference in allele frequencies.
- [Neutral lineage](martingale-orthogonality-of-drift-increments-alo.md): the conditional binomial sampling law and $H_0$ for a possibly random ancestor.
- [Extended logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/extended-logarithm-as-an-order-isomorphism/an-order-preserving-bijection-including-the-endp.md): the natural logarithm on positive finite inputs, with $\log 0=-\infty$.

## Proof depends on

- [One-generation heterozygosity decay](../../../population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/integral-binomial-heterozygosity.md): the factor $1-1/M$ for any starting frequency in $[0,1]$ and $M\ge1$.
- [Wright–Fisher heterozygosity decay](../../../population-genetics/wright-fisher-markov-chain/sum-mat-pow-mul-heterozygosity.md): the $t$-generation factor on a fixed $M$-copy grid.
- [Pythagorean identity for martingale increments](../../../../Probability/martingales/square-integrable-martingales/integral-sub-sq-eq.md): the mean squared increment as a difference of second moments for a square-integrable martingale.
- [Loss](../../../population-genetics/wright-fisher-markov-chain/wright-fisher-prob-zero-zero.md) and [fixation](../../../population-genetics/wright-fisher-markov-chain/wright-fisher-prob-last-last.md): absorption at frequencies $0$ and $1$, respectively, for each copy count.
- [Lower bound](../../../../GameTheory/mechanism-design/simple-versus-optimal-mechanisms/le-neg-log-one-sub.md): $u\le-\log(1-u)$ for $u<1$.
- [Upper bound](../../../../GameTheory/mechanism-design/simple-versus-optimal-mechanisms/neg-log-one-sub-le.md): $-\log(1-u)\le u/(1-u)$ for $u<1$.

## Expansion

- The product formula for expected heterozygosity along a finite neutral
  lineage with varying $M_e\ge1$, off-grid starts and zero-step edges.
- The identity $2f_2=H_0-2\mathbb E[p_{\rm desc}(1-p_{\rm desc})]$
  for the same lineage.

## Sources

- S. Soraggi and C. Wiuf, *General theory for stochastic admixture graphs and F-statistics* (2019), <https://doi.org/10.1016/j.tpb.2018.12.002>, <https://arxiv.org/abs/1807.07593>, equation (10), for the diffusion counterpart. The discrete product, endpoint and logarithmic bounds are derived above.
