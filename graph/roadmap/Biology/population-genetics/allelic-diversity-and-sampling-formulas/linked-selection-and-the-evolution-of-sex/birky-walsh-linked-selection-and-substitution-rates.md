# Birky–Walsh theorem on linked selection and rates of molecular evolution

Selection at linked sites reduces the effective size at a locus but leaves the substitution rate of strictly neutral mutations equal to the mutation rate; only selected mutations change their rates, advantageous ones substituting more slowly and slightly deleterious ones faster.

Let a diploid population have census size $N$ and let linked selection (hitchhiking or background selection) reduce the effective size at a focal locus to $N_e \le N$. Let new mutations arise at rate $u$ per gene per generation, each with selection coefficient $s$ and initial frequency $1/(2N)$, and let the fixation probability be given by Kimura's diffusion formula with effective size $N_e$.

**Theorem (Birky and Walsh, 1988).** Under the hypotheses above the long-run substitution rate $k(s) = 2Nu\,P_{\mathrm{fix}}(s)$ satisfies $k(0) = u$ for every $N_e$, while for $s \ne 0$ it depends on $N_e$ through

$$
k(s) = 2Nu\,\frac{1 - e^{-2N_e s/N}}{1 - e^{-4N_e s}},
$$

so $k(s)$ increases with $N_e$ when $s > 0$ and decreases with $N_e$ when $s < 0$: reducing $N_e$ by linked selection slows adaptive substitution and accelerates the fixation of slightly deleterious mutations, while neutral divergence is unchanged.

## Depends on

- [Kimura's fixation probability](../../diffusion-theory/wright-fisher-diffusion/kimura-fixation.md)

## Proof depends on

- [Kimura's fixation probability](../../diffusion-theory/wright-fisher-diffusion/kimura-fixation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Fixation probability of neutral and selected mutations as functions of N_e and s.
2. Linked selection as a reduction of N_e at the focal site.
3. Invariance of the neutral rate and monotone change of selected substitution rates.

## Sources

- [C. W. Birky Jr. and J. B. Walsh, *Effects of linkage on rates of molecular evolution*, Proc. Natl. Acad. Sci. USA 85 (1988), 6414–6418](https://doi.org/10.1073/pnas.85.17.6414)
