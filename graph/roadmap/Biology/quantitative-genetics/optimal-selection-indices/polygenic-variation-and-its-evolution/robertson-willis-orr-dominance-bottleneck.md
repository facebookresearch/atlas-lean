# Increase of additive variance after inbreeding at loci with dominance

At a locus with a recessive allele, mild drift increases the expected additive variance within derived populations exactly when the recessive allele has frequency below one half, as computed from the neutral diffusion.

Let a biallelic locus have genotypic values $0,0,a$ ($a\ne0$) for $AA,Aa,aa$, let the ancestral population be in Hardy–Weinberg proportions with frequency $q\in(0,1)$ of $a$, and let derived populations evolve by neutral drift in the diffusion limit, so that their allele frequency $Q$ follows the neutral Wright–Fisher diffusion with generator $\tfrac12x(1-x)\,d^2/dx^2$ in time $\tau$ and inbreeding coefficient $F=1-e^{-\tau}$; within each derived population Hardy–Weinberg proportions hold, so its additive variance is $f(Q)$ with $f(x)=2a^2x^3(1-x)$.

**Theorem (Robertson, 1952; Willis and Orr, 1993).** Under the hypotheses above

$$
\left.\frac{d}{dF}\,\mathbb{E}f(Q)\right|_{F=0}=\tfrac12q(1-q)f''(q)=6a^2q^2(1-q)(1-2q),
$$

which is positive exactly when $q<\tfrac12$. For a finite bottleneck the sign of the change is determined by the actual law of $Q$, not by its first two moments.

## Depends on

None.

## Proof depends on

- [Additive genetic variance](../../fisher-s-decomposition-of-genetic-variance/add-var.md)
- [Neutral drift of the mean of an additive trait under the infinitesimal model](../../mendelian-segregation-and-the-infinitesimal-mode/neutral-drift-of-a-quantitative-trait-mean.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Single-locus dominance model under inbreeding.
2. Expected additive variance across inbred replicate populations.
3. Threshold condition for increase.

## Sources

- [A. Robertson, *The effect of inbreeding on the variation due to recessive genes*, Genetics 37 (1952), 189-207](https://doi.org/10.1093/genetics/37.2.189)
- [J. H. Willis and H. A. Orr, *Increased heritable variation following population bottlenecks: the role of dominance*, Evolution 47 (1993), 949-957](https://doi.org/10.1111/j.1558-5646.1993.tb01249.x)
