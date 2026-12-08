# Local false sign rate and its lfdr bound

This page defines the local false sign rate, the condition-specific significance measure that mash reports for each effect, and compares it with the local false discovery rate. The question is how confident we can be in the sign of one effect in one condition.

In the [mash model](mash-mixture-prior-and-marginal-likelihood.md), $b_{jr}$ is the true value of effect $j$ in condition $r$, and $D$ denotes the available data (the observed estimates and their standard errors). The posterior of the effect vector $b_j$ is a normal mixture ([Posterior of an effect vector in the mash model](posterior-of-an-effect-vector-in-the-mash-model.md)), so the posterior of each entry $b_{jr}$ is a univariate normal mixture. The local false discovery rate (lfdr) of effect $j$ in condition $r$ is $P(b_{jr} = 0 \mid D)$.

**Definition.** The **local false sign rate** of effect $j$ in condition $r$ is
$$\mathrm{lfsr}_{jr} = \min\{P(b_{jr} \ge 0 \mid D),\ P(b_{jr} \le 0 \mid D)\},$$
computed from the univariate normal-mixture marginals. In words, this is the definition of the local false sign rate lfsr_jr as the minimum of P(b_jr ≥ 0 | D) and P(b_jr ≤ 0 | D). It is at least the local false discovery rate $P(b_{jr} = 0 \mid D)$.

## Proof sketch

Because $P(b_{jr} \ge 0) + P(b_{jr} \le 0) = 1 + P(b_{jr} = 0)$, the smaller of the two is at least $P(b_{jr} = 0)$. So declaring "confident sign" whenever $\mathrm{lfsr} \le \alpha$, for a threshold $\alpha$, is more conservative than thresholding the lfdr, and it is less sensitive to the shape of the prior near zero.

## Depends on

- [The mash mixture prior and its marginal likelihood](mash-mixture-prior-and-marginal-likelihood.md)
- [Posterior of an effect vector in the mash model](posterior-of-an-effect-vector-in-the-mash-model.md)

## Proof depends on

None.

## Sources

- S. M. Urbut, G. Wang, P. Carbonetto and M. Stephens, "Flexible statistical methods for estimating and testing effects in genomic studies with multiple conditions", Nature Genetics 51 (2019), 187–195 (online 2018), Online Methods, "Posterior calculations" (lfsr definition, credited to Stephens, Biostatistics 18 (2017)), <https://doi.org/10.1038/s41588-018-0268-8>, PMCID PMC6309609.
