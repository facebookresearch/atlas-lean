# Derrida-Manrubia-Zanette theorem on repeated ancestors in biparental genealogical trees

In a closed biparental population, about $80\%$ of the individuals living many generations ago are ancestors of any given present individual, and rescaled repetition counts follow a stationary limit law.

Let $N \to \infty$ and consider a closed population of $N$ individuals per generation in which each individual has two parents chosen uniformly and independently from the previous generation. For a present individual and a generation $G$ in the past with $G - \log_2 N \to \infty$, let $r_j$ be the number of times individual $j$ of generation $G$ appears in the present individual's genealogical tree of depth $G$ (its number of genealogical paths), so that $\sum_j r_j = 2^G$.

**Theorem (Derrida, Manrubia and Zanette, 2000).** The fraction of individuals of generation $G$ with $r_j \ge 1$ converges in probability to the positive root $w \approx 0.7968$ of

$$
w = 1 - e^{-2w},
$$

and the empirical distribution of $r_jN/2^G$ over the ancestors converges to the law of the martingale limit $W$ of a Galton-Watson process with Poisson$(2)$ offspring, conditioned on $W \gt 0$. Thus genealogical contributions stabilise after about $\log_2 N$ generations.

## Depends on

- [Genealogies within a fixed pedigree](../../../coalescent-theory/structured-coalescent/fixed-pedigree-versus-averaged-genealogy.md)

## Proof depends on

- [Genealogy](../../../../Probability/branching-processes/galton-watson-process/genealogy.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Random biparental mating model and the genealogical tree with repeated ancestors.
2. Forward description of descendants of a past individual as a branching process with Poisson$(2)$ offspring, until saturation.
3. Survival probability $w = 1 - e^{-2w}$ and convergence of rescaled repetition counts to the conditioned martingale limit.

## Sources

- [Derrida, Manrubia and Zanette, *On the Genealogy of a Population of Biparental Individuals*, Journal of Theoretical Biology (2000)](https://doi.org/10.1006/jtbi.2000.1095)
