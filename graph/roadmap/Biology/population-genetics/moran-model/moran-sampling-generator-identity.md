# Generator identity for Moran sampling

Let $N\ge 1$ be an integer. Write $Q_N$ for the neutral mutant count
generator on the pair clock, $D_N$ for Kingman's block-counting generator
restricted to the positive counts through $N$, and $H_N$ for the all-mutant
sampling matrix. With transition rates indexed by starting state first,

$$Q_N H_N=H_N D_N^{\mathsf T}.$$

In entries, for $0<x<N$ and $2\le a\le N$ this says

$$\frac{x(N-x)}{2}\bigl(H_N(x+1,a)-2H_N(x,a)+H_N(x-1,a)\bigr)
=\binom a2\bigl(H_N(x,a-1)-H_N(x,a)\bigr).$$

The matrix identity includes $x=0$, $x=N$ and $a=1$. In each of these
cases both entries are zero, with no evaluation outside the row or column
range. These cases cover the entire matrix for $N=1$.

## Depends on

- [The pair clock for neutral Moran replacements](neutral-moran-pair-clock.md)
- [Mutant count generator on the Moran pair clock](neutral-moran-count-generator.md)
- [Moran rate matrix](../selection-migration-and-transmission/fitness-landscapes/moran-rate-matrix.md)
- [Ancestral counts on the Moran pair clock](neutral-moran-ancestry.md)
- [Kingman's block-counting generator](../../coalescent-theory/ancestral-lineage-counting-and-tavar-s-formula/block-counting-generator.md)
- [The all-mutant sampling matrix](moran-sampling-matrix.md)

## Proof depends on

- [Binomial formula for the hypergeometric mass](../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-real-of-le.md)
- [Vanishing above the number of marked items](../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/hypergeometric-real-of-lt-2.md)

## Sources

- S. Jansen and N. Kurt, [*On the notion(s) of duality for Markov processes*](https://arxiv.org/abs/1210.7193v2), Probability Surveys 11 (2014), 59–120, §1, (2)–(4) and the implication before Proposition 1.2; Examples 4.6–4.7 (ordered-pair rate $1/2$, counting nonmutants in their set $A$).
- E. Baake, L. Esercito and S. Hummel, [*Lines of descent in a Moran model with frequency-dependent selection and mutation*](https://arxiv.org/abs/2011.08888v3), Stochastic Processes and their Applications 160 (2023), 409–457, (2.1), (2.3) and §5, p. 22, first display after (5.1). Only the identity between the two **neutral parts** for the interior entries is used here, with both operators in units of $N/2$ source time units.
