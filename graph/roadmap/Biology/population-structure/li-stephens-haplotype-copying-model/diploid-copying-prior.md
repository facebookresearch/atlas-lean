# Diploid Li–Stephens copying prior

Fix $K\ge 1$ reference haplotypes and a switch probability $\rho\in[0,1]$.
At each site the state is an ordered pair in $I^2$, where $I=\{1,\ldots,K\}$.
Each coordinate names the template copied by one chromosome. The same template
may occur twice.

Take two independent copies of the hidden chain in the
[haploid model](hmm.md). Their joint prior consists of an initial probability
distribution $\pi$ and a stochastic transition matrix $P_\rho$ on $I^2$.
For $i,j,a,b\in I$,

$$
\pi(i,j)=\frac{1}{K^2},\qquad
P_\rho((i,j),(a,b))=\tau_\rho(i,a)\,\tau_\rho(j,b),
$$

where $\tau_\rho(i,a)=(1-\rho)\mathbf 1_{i=a}+\rho/K$ is the
[haploid copying transition](trans.md). The distribution $\pi$ and each row
of $P_\rho$ assign nonnegative weights of total mass one to $I^2$, with no
multiplicity factor for distinct templates.

## Depends on

- [The Li–Stephens copying model](hmm.md)
- [Li–Stephens copying transition probability](trans.md)
- [Weight of an event under a finite weight](../../../Probability/moments/finite-probability-moments-least-squares-and-mod/prob.md)

## Proof depends on

- [Uniform initial law over haplotypes sums to one](init-sum.md)
- [Li–Stephens transition rows sum to one](trans-row-sum.md)
- [Event weights of product events under a product weight](../../../Probability/moments/finite-probability-moments-least-squares-and-mod/prob-prod.md)

## Sources

- Y. Li, C. J. Willer, J. Ding, P. Scheet and G. R. Abecasis, [*MaCH: Using Sequence and Genotype Data to Estimate Haplotypes and Unobserved Genotypes*](https://pmc.ncbi.nlm.nih.gov/articles/PMC3175618/), Genetic Epidemiology 34 (2010), 816–834, PMC author manuscript, Appendix, “Hidden Markov Model” and “Parameter Estimation” (ordered templates, uniform initial choice and transition table, with the same crossover parameter at each interval here).
- S. R. Browning and B. L. Browning, [*Rapid and Accurate Haplotype Phasing and Missing-Data Inference for Whole-Genome Association Studies By Use of Localized Haplotype Clustering*](https://pmc.ncbi.nlm.nih.gov/articles/PMC2265661/), American Journal of Human Genetics 81 (2007), 1084–1097, “The Induced HMM”, last two paragraphs (ordered-pair product convention for a cluster model).
