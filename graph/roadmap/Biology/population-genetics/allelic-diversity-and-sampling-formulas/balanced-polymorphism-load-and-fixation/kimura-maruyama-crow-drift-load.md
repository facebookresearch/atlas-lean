# Kimura–Maruyama–Crow drift load in small populations

In a finite population slightly deleterious mutations can drift to fixation, so the mutation load exceeds the Haldane–Muller value and is largest for intermediate selection; Kimura, Maruyama and Crow computed this drift load from the stationary diffusion distribution.

Let a diploid locus in a population of effective size $N$ mutate from the normal allele to a deleterious allele at rate $u > 0$, with back mutation rate $v > 0$, the deleterious allele having fitness effect $-s$ in homozygotes and $-hs$ in heterozygotes ($s > 0$, $0 \le h \le 1$), and let the frequency follow the stationary Wright distribution.

**Theorem (Kimura, Maruyama and Crow, 1963).** Under the hypotheses above, the expected load at stationarity is $L = \mathbb{E}[2hs\,x(1-x) + s\,x^2]$ under the Wright density $\phi(x) \propto x^{4Nu-1}(1-x)^{4Nv-1}e^{-2Ns(2hx + (1-2h)x^2)}$, and in the limit of small back mutation

$$
L \to \begin{cases} 2u & (4Nhs \gg 1), \\ s\,\frac{u}{u+v} & (Ns \to 0), \end{cases}
$$

where the second limit also requires $N(u+v) \to 0$, so that the population is nearly always fixed for one allele; $L$ exceeds the deterministic value and passing through a maximum at intermediate $Ns$ of order one, where fixation of deleterious alleles by drift dominates.

## Depends on

- [Wright's stationary density of the Wright–Fisher diffusion](../../diffusion-theory/wright-fisher-diffusion/wright-density.md)

## Proof depends on

- [Wright's stationary density of the Wright–Fisher diffusion](../../diffusion-theory/wright-fisher-diffusion/wright-density.md)
- [Haldane–Muller load](../../mutation-selection-balance/load-mult-at-equilibrium.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Stationary distribution of a deleterious allele under mutation, selection and drift.
2. Expected load per locus.
3. Maximisation of the load at intermediate N s.

## Sources

- [M. Kimura, T. Maruyama and J. F. Crow, *The mutation load in small populations*, Genetics 48 (1963), 1303–1312](https://doi.org/10.1093/genetics/48.10.1303)
