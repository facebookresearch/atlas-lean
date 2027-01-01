# When Kimura's formula determines a fixation effective size

Fix an initial allele frequency $0 < x < 1$ and a fixation probability $q \in [0,1]$.
Write $u_\sigma(x)$ for Kimura's fixation probability at scaled selection coefficient $\sigma$.
For a genic selection coefficient $s \in \mathbb R$ per generation, call a positive real number
$N_e$ a **fixation effective size** in diploid units if

$$u_{2N_e s}(x) = q.$$

The comparison holds the initial frequency fixed, not the initial number of copies.

- For $s > 0$, there is exactly one such size if $x < q < 1$ and none otherwise.
- For $s < 0$, there is exactly one such size if $0 < q < x$ and none otherwise.
- For $s = 0$, every positive size matches if $q = x$ and none matches otherwise.

If the selection coefficient can also vary, two sizes $N,M > 0$ with respective coefficients
$s,r \in \mathbb R$ give the same fixation probability at $x$ if and only if $Ns = Mr$.

## Depends on

- [Kimura's fixation probability with scaled selection coefficient $\sigma = 2Ns$](../../diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md)

## Proof depends on

- [Strict increase of fixation probability in the scaled selection coefficient](../../diffusion-theory/selection-and-dominance-in-kimura-s-fixation-pro/strict-mono-kimura-fixation-in-sigma.md)
- [Continuity in the scaled selection coefficient at neutrality](../../diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/continuous-at-kimura-fixation-zero.md)
- [Nonvanishing denominator away from neutrality](../../diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/one-sub-exp-ne-zero.md)
- [Vanishing fixation probability under increasingly negative selection](../../../detecting-selection/distribution-of-fitness-effects/tendsto-kimura-fixation-at-bot.md)
- [Allele-relabeling symmetry of Kimura's formula](../../diffusion-theory/selection-and-dominance-in-kimura-s-fixation-pro/kimura-fixation-neg.md)
- [Intermediate value theorem on a closed interval](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Expansion

The range of $\sigma \mapsto u_\sigma(x)$ over all real $\sigma$ at a fixed interior frequency $x$.

## Sources

- ATLAS, `MathlibExt.Biology.PopulationGenetics.Diffusion.kimuraFixation`, for the formula and the scaling convention only. The criterion for a matching size is derived here.
