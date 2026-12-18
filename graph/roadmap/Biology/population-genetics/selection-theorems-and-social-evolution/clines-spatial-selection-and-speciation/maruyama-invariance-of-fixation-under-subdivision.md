# Maruyama's invariance of fixation probability under conservative migration

If migration among demes conserves deme sizes and selection is genic and equal in all demes, the fixation probability of a new mutant in a subdivided population equals that in an unstructured population of the same total size, as Maruyama showed with the diffusion approximation.

Let a haploid population consist of $K$ demes of fixed sizes $N_1, \dots, N_K$, $N_T = \sum_kN_k$, connected by conservative migration (deme sizes unchanged) whose migration graph is irreducible, let a mutant have selective advantage $s$ in every deme with no dominance, and let $N_Ts$ be of order one.

**Theorem (Maruyama, 1970).** Under the hypotheses above, the size-weighted mean frequency has no drift from migration, and the fixation probability of a single mutant is, to the diffusion approximation,

$$
u(s) = \frac{1 - e^{-2s}}{1 - e^{-2N_Ts}} \quad (s \ne 0), \qquad u(0) = \frac{1}{N_T},
$$

the neutral value being the continuous limit as $s \to 0$; the result is independent of the number of demes and the migration pattern. Without irreducibility (disconnected demes) global fixation can fail, and with dominance or unequal selection the invariance is lost.

## Depends on

- [Kimura's fixation probability](../../diffusion-theory/wright-fisher-diffusion/kimura-fixation.md)

## Proof depends on

- [Kimura's fixation probability](../../diffusion-theory/wright-fisher-diffusion/kimura-fixation.md)
- [Identity-by-descent recursion in Wright's island model](../../wright-s-island-model/island-step.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Conservative migration and the size-weighted mean frequency.
2. Diffusion for the weighted mean under genic selection.
3. Fixation probability and its neutral limit.

## Sources

- [T. Maruyama, *On the fixation probability of mutant genes in a subdivided population*, Genet. Res. 15 (1970), 221–225](https://doi.org/10.1017/s0016672300001543)
