# Slutsky-Mirny theorem: rough sequence-dependent landscapes create a speed-stability paradox resolved by two-mode search

A protein sliding on DNA in a rough sequence-dependent energy landscape diffuses exponentially slower as the roughness grows, so fast search and stable target binding conflict; a protein switching between search and recognition modes resolves the paradox.

Let the protein's binding energy to DNA site $i$ be Gaussian with standard deviation $\sigma$ (in energy units) independently across sites, and let it slide by nearest-neighbour hops with rates of Arrhenius type, alternating with three-dimensional excursions. Let $M$ be the DNA length in sites, $\tau_{1}$ and $\tau_{3}$ the mean durations of sliding rounds and excursions, and $\bar n$ the mean number of distinct sites scanned per sliding round.

**Theorem (Slutsky and Mirny, 2004).** Under the hypotheses above, the effective one-dimensional diffusion coefficient is suppressed as below, the mean search time is $t_s=(M/\bar n)(\tau_1+\tau_3)$ and is minimized when $\tau_1=\tau_3$, so fast search requires $\sigma$ of order at most $k_BT$, whereas specific binding stable enough for function requires a target energy gap of many $k_BT$:

$$
D_1(\sigma)=D_1(0)\,\exp\Bigl(-\frac{\sigma^{2}}{(k_BT)^{2}}\Bigr),\qquad t_s=\frac{M}{\bar n}\,(\tau_1+\tau_3).
$$

The suppression formula is Zwanzig's result for diffusion in a Gaussian rough potential, a form of the harmonic-mean (Lifson-Jackson) effective diffusivity; a two-state protein, smooth landscape in search mode and rugged in recognition mode, achieves both speed and stability.

## Depends on

None.

## Proof depends on

- [Lifson–Jackson harmonic-mean formula for periodic diffusivity](../../../../Probability/stochastic-processes/multiscale-sde-homogenization/lifson-jackson-and-shear-flow-capstone/lifson-jackson-harmonic-mean-diffusivity-formula.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Diffusion in a random Gaussian energy landscape and the effective diffusion coefficient.
2. Mean search time combining sliding and three-dimensional excursions; optimal partition.
3. Stability requirement on the target binding energy and the resulting paradox.
4. Two-state (search/recognition) model and its optimal parameters.

## Sources

- [M. Slutsky and L. A. Mirny, *Kinetics of protein-DNA interaction: facilitated target location in sequence-dependent potential*, Biophysical Journal 87(6) (2004), 4021-4035.](https://doi.org/10.1529/biophysj.104.050765)
