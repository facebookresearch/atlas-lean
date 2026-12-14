# Weak-selection expansion of Kimura's fixation probability

Fix an initial allele frequency $0<p<1$. Let $u_\sigma(p)$ be [Kimura's fixation probability](kimura-fixation.md) at scaled selection parameter $\sigma$, with $u_0(p)=p$. Its derivative in $\sigma$ at zero is $p(1-p)$, that is,

$$\lim_{\sigma\to0,\,\sigma\ne0}\frac{u_\sigma(p)-p}{\sigma}=p(1-p).$$

## Depends on

- [Kimura's fixation probability](kimura-fixation.md)

## Proof depends on

None.

## Sources

- A. Robertson, "A theory of limits in artificial selection", *Proceedings of the Royal Society of London. Series B, Biological Sciences* 153 (1960), 234, <https://doi.org/10.1098/rspb.1960.0099>, p. 236, equations (3) and (4) and the sentence immediately after (4): for a pair of alleles with additive effects, the genotypes having selective advantages $1 - \tfrac12 s$, $1$ and $1 + \tfrac12 s$, in a population of effective size $N$, the chance of fixation of a gene of initial frequency $q$ is $(1 - e^{-2Nsq})/(1 - e^{-2Ns})$, which is $u_\sigma(q)$ with $\sigma = Ns$, and the slope at zero is $q(1-q)$.
